#include <dlfcn.h>
#include <stdint.h>
#include <stdbool.h>
#include <unistd.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <fcntl.h>
#include <ifaddrs.h>
#include <arpa/inet.h>
#include <sys/socket.h>
#include <sys/select.h>

typedef void* id;
typedef void* Class;
typedef void* SEL;
typedef void* CFStringRef;
typedef void* CFAllocatorRef;
typedef void* dispatch_queue_t;

typedef Class (*objc_getClass_t)(const char* name);
typedef SEL (*sel_registerName_t)(const char* str);
typedef CFStringRef (*CFStringCreateWithCString_t)(CFAllocatorRef alloc, const char* cStr, uint32_t encoding);
typedef void (*dispatch_after_f_t)(uint64_t when, dispatch_queue_t queue, void* context, void (*work)(void*));
typedef uint64_t (*dispatch_time_t_fn)(uint64_t when, int64_t delta);
typedef void (*connect_msgSend_t)(id, SEL, id, CFStringRef, CFStringRef, id, id);
typedef void (*MSHookFunction_t)(void* symbol, void* replace, void** result);

struct BlockDescriptor {
    unsigned long reserved;
    unsigned long size;
};

struct GlobalBlock {
    void* isa;
    int flags;
    int reserved;
    void* invoke;
    struct BlockDescriptor* descriptor;
};

static void noop_block_invoke(void* block, uint64_t arg) {
}

static struct BlockDescriptor kBlockDesc = { 0, sizeof(struct GlobalBlock) };
static struct GlobalBlock kNoopBlock = {
    NULL,
    (1 << 28) | (1 << 29),
    0,
    (void*)noop_block_invoke,
    &kBlockDesc
};

static id g_manager = NULL;
static bool g_hooked_mac = false;
static void* orig_GetMacAddress = NULL;

static const void* hooked_GetMacAddress(const void* this_ptr) {
    return (const uint8_t*)this_ptr + 0x138;
}

static bool auto_discover_host(uint16_t port, char* out_ip, size_t out_len) {
    struct ifaddrs* ifap = NULL;
    if (getifaddrs(&ifap) != 0 || !ifap) return false;

    uint32_t local_ip = 0;
    uint32_t netmask = 0;
    for (struct ifaddrs* ifa = ifap; ifa; ifa = ifa->ifa_next) {
        if (!ifa->ifa_addr || ifa->ifa_addr->sa_family != AF_INET) continue;
        if (strcmp(ifa->ifa_name, "en0") == 0) {
            local_ip = ntohl(((struct sockaddr_in*)ifa->ifa_addr)->sin_addr.s_addr);
            netmask = ntohl(((struct sockaddr_in*)ifa->ifa_netmask)->sin_addr.s_addr);
            break;
        }
    }
    freeifaddrs(ifap);
    if (!local_ip) return false;

    int sock = socket(AF_INET, SOCK_DGRAM, 0);
    if (sock < 0) return false;
    fcntl(sock, F_SETFL, O_NONBLOCK);

    uint8_t probe[52] = {
        0x8f, 0xff, 0x00, 0x01, 0x82, 0xff, 0x00, 0x01, 0x00, 0x00, 0xff, 0xff,
        0x00, 0x00, 0x05, 0x70, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x13, 0x88,
        0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x12, 0x34, 0x56, 0x78
    };

    uint32_t subnet = local_ip & netmask;
    for (uint32_t host = 1; host <= 254; host++) {
        uint32_t target = subnet | host;
        if (target == local_ip) continue;
        struct sockaddr_in dst;
        memset(&dst, 0, sizeof(dst));
        dst.sin_family = AF_INET;
        dst.sin_port = htons(port);
        dst.sin_addr.s_addr = htonl(target);
        sendto(sock, probe, sizeof(probe), 0, (struct sockaddr*)&dst, sizeof(dst));
    }

    fd_set rfds;
    FD_ZERO(&rfds);
    FD_SET(sock, &rfds);
    struct timeval tv = { 0, 350000 };

    bool found = false;
    if (select(sock + 1, &rfds, NULL, NULL, &tv) > 0) {
        uint8_t resp[64];
        struct sockaddr_in src;
        socklen_t slen = sizeof(src);
        if (recvfrom(sock, resp, sizeof(resp), 0, (struct sockaddr*)&src, &slen) > 0) {
            inet_ntop(AF_INET, &src.sin_addr, out_ip, (socklen_t)out_len);
            found = true;
        }
    }
    close(sock);
    return found;
}

static void attempt_connect(void* ctx) {
    void* rtld = dlopen(NULL, RTLD_NOW);
    objc_getClass_t p_objc_getClass = (objc_getClass_t)dlsym(rtld, "objc_getClass");
    sel_registerName_t p_sel_registerName = (sel_registerName_t)dlsym(rtld, "sel_registerName");
    void* p_objc_msgSend = dlsym(rtld, "objc_msgSend");
    CFStringCreateWithCString_t p_CFStringCreateWithCString = (CFStringCreateWithCString_t)dlsym(rtld, "CFStringCreateWithCString");
    dispatch_after_f_t p_dispatch_after_f = (dispatch_after_f_t)dlsym(rtld, "dispatch_after_f");
    dispatch_time_t_fn p_dispatch_time = (dispatch_time_t_fn)dlsym(rtld, "dispatch_time");
    dispatch_queue_t main_q = (dispatch_queue_t)dlsym(rtld, "_dispatch_main_q");

    if (!p_objc_getClass || !p_sel_registerName || !p_objc_msgSend || !p_CFStringCreateWithCString) return;

    if (!kNoopBlock.isa) {
        kNoopBlock.isa = dlsym(rtld, "_NSConcreteGlobalBlock");
    }

    void* citra = dlopen("@rpath/Citra.framework/Citra", RTLD_NOLOAD);
    if (citra) {
        void* sym = dlsym(citra, "_ZN7Network13GetRoomMemberEv");
        Dl_info info;
        if (sym && dladdr(sym, &info) && info.dli_fbase) {
            uint8_t* fbase = (uint8_t*)info.dli_fbase;
            *(fbase + 0x1162780) = 1;
        }

        if (!g_hooked_mac) {
            void* mac_fn = dlsym(citra, "_ZNK7Network10RoomMember13GetMacAddressEv");
            void* sub = dlopen("@rpath/CydiaSubstrate.framework/CydiaSubstrate", RTLD_NOLOAD);
            MSHookFunction_t p_MSHookFunction = (MSHookFunction_t)dlsym(sub ? sub : rtld, "MSHookFunction");
            if (mac_fn && p_MSHookFunction) {
                p_MSHookFunction(mac_fn, (void*)hooked_GetMacAddress, &orig_GetMacAddress);
                g_hooked_mac = true;
            }
        }
    }

    const uint32_t kCFStringEncodingUTF8 = 0x08000100;

    Class udClass = p_objc_getClass("NSUserDefaults");
    if (udClass) {
        id stdDefaults = ((id (*)(id, SEL))p_objc_msgSend)(udClass, p_sel_registerName("standardUserDefaults"));
        if (stdDefaults) {
            SEL setObjSel = p_sel_registerName("setObject:forKey:");
            CFStringRef dummyUrl = p_CFStringCreateWithCString(NULL, "https://citra-emu.org", kCFStringEncodingUTF8);
            CFStringRef key1 = p_CFStringCreateWithCString(NULL, "ManicEMU.webAPIURL", kCFStringEncodingUTF8);
            CFStringRef key2 = p_CFStringCreateWithCString(NULL, "web_api_url", kCFStringEncodingUTF8);
            ((void (*)(id, SEL, CFStringRef, CFStringRef))p_objc_msgSend)(stdDefaults, setObjSel, dummyUrl, key1);
            ((void (*)(id, SEL, CFStringRef, CFStringRef))p_objc_msgSend)(stdDefaults, setObjSel, dummyUrl, key2);
        }
    }

    Class mmClass = p_objc_getClass("MultiplayerManager");
    Class nrClass = p_objc_getClass("NetworkRoom");

    if (mmClass && nrClass && kNoopBlock.isa) {
        SEL respSel = p_sel_registerName("respondsToSelector:");
        if (!g_manager) {
            SEL sharedSel = p_sel_registerName("shared");
            SEL sharedInstSel = p_sel_registerName("sharedInstance");

            if (((bool (*)(id, SEL, SEL))p_objc_msgSend)(mmClass, respSel, sharedSel)) {
                g_manager = ((id (*)(id, SEL))p_objc_msgSend)(mmClass, sharedSel);
            } else if (((bool (*)(id, SEL, SEL))p_objc_msgSend)(mmClass, respSel, sharedInstSel)) {
                g_manager = ((id (*)(id, SEL))p_objc_msgSend)(mmClass, sharedInstSel);
            } else {
                id allocObj = ((id (*)(id, SEL))p_objc_msgSend)(mmClass, p_sel_registerName("alloc"));
                g_manager = ((id (*)(id, SEL))p_objc_msgSend)(allocObj, p_sel_registerName("init"));
            }
        }

        if (g_manager) {
            SEL stateSel = p_sel_registerName("state");
            uint64_t state = 0;
            if (((bool (*)(id, SEL, SEL))p_objc_msgSend)(g_manager, respSel, stateSel)) {
                state = ((uint64_t (*)(id, SEL))p_objc_msgSend)(g_manager, stateSel);
            }

            if (state >= 3) {
                return;
            }

            if (state <= 1) {
                char host_ip[64] = {0};
                uint16_t port = 24872;

                if (!auto_discover_host(port, host_ip, sizeof(host_ip))) {
                    if (p_dispatch_after_f && p_dispatch_time && main_q) {
                        p_dispatch_after_f(p_dispatch_time(0, 3000000000LL), main_q, NULL, attempt_connect);
                    }
                    return;
                }

                char username[32];
                snprintf(username, sizeof(username), "Player_%u", 1000 + (arc4random() % 9000));

                id roomAlloc = ((id (*)(id, SEL))p_objc_msgSend)(nrClass, p_sel_registerName("alloc"));
                SEL initRoomSel = p_sel_registerName("initWithName:details:ip:gameName:port:hasPassword:maxPlayers:numberOfPlayers:");

                CFStringRef name = p_CFStringCreateWithCString(NULL, "AzaharLAN", kCFStringEncodingUTF8);
                CFStringRef details = p_CFStringCreateWithCString(NULL, "Local", kCFStringEncodingUTF8);
                CFStringRef ip = p_CFStringCreateWithCString(NULL, host_ip, kCFStringEncodingUTF8);
                CFStringRef game = p_CFStringCreateWithCString(NULL, "3DS Game", kCFStringEncodingUTF8);

                id room = ((id (*)(id, SEL, CFStringRef, CFStringRef, CFStringRef, CFStringRef, uint16_t, bool, int64_t, int64_t))p_objc_msgSend)(
                    roomAlloc, initRoomSel, name, details, ip, game, port, false, (int64_t)4, (int64_t)1
                );

                CFStringRef user = p_CFStringCreateWithCString(NULL, username, kCFStringEncodingUTF8);
                CFStringRef pass = p_CFStringCreateWithCString(NULL, "", kCFStringEncodingUTF8);

                SEL connectSel = p_sel_registerName("connect:withUsername:andPassword:withErrorChange:withStateChange:");
                connect_msgSend_t fn_connect = (connect_msgSend_t)p_objc_msgSend;
                fn_connect(g_manager, connectSel, room, user, pass, (id)&kNoopBlock, (id)&kNoopBlock);
            }
        }
    }
if (p_dispatch_after_f && p_dispatch_time && main_q) {
p_dispatch_after_f(p_dispatch_time(0, 3000000000LL), main_q, NULL, attempt_connect);
}
}
__attribute__((constructor))
static void init_bridge(void) {
void* rtld = dlopen(NULL, RTLD_NOW);
dispatch_after_f_t p_dispatch_after_f = (dispatch_after_f_t)dlsym(rtld, "dispatch_after_f");
dispatch_time_t_fn p_dispatch_time = (dispatch_time_t_fn)dlsym(rtld, "dispatch_time");
dispatch_queue_t main_q = (dispatch_queue_t)dlsym(rtld, "_dispatch_main_q");
if (p_dispatch_after_f && p_dispatch_time && main_q) {
p_dispatch_after_f(p_dispatch_time(0, 4000000000LL), main_q, NULL, attempt_connect);
}
}
