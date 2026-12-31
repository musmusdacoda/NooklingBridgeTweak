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

typedef struct {
    void* ptr;
    void* ctrl;
} WeakPtr;

typedef void* (*lock_t)(void* ctrl);
typedef void (*release_weak_t)(void* ctrl);
typedef uint32_t (*GetState_t)(void* member);
typedef void (*SendWifiPacket_t)(void* member, void* packet);

static lock_t p_lock = NULL;
static release_weak_t p_release_weak = NULL;
static GetState_t p_GetState = NULL;
static SendWifiPacket_t p_SendWifiPacket = NULL;
static void* p_GetRoomMember = NULL;
static void* orig_SendPacket = NULL;

static void hooked_SendPacket(void* packet) {
    if (!p_GetRoomMember || !p_lock || !p_GetState || !p_SendWifiPacket) return;
    WeakPtr wp = { NULL, NULL };
    asm volatile(
        "mov x8, %0\n"
        "blr %1\n"
        :
        : "r"(&wp), "r"(p_GetRoomMember)
        : "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "x30", "memory"
    );
    void* locked_ctrl = NULL;
    if (wp.ctrl) {
        locked_ctrl = p_lock(wp.ctrl);
        if (p_release_weak) p_release_weak(wp.ctrl);
    }
    if (locked_ctrl && wp.ptr) {
        uint32_t st = p_GetState(wp.ptr);
        if (st == 3 || st == 4) {
            memcpy((uint8_t*)packet + 0x20, (uint8_t*)wp.ptr + 0x138, 6);
            p_SendWifiPacket(wp.ptr, packet);
        }
    }
    if (locked_ctrl && p_release_weak) p_release_weak(locked_ctrl);
}

struct BlockDescriptor { unsigned long reserved; unsigned long size; };
struct GlobalBlock { void* isa; int flags; int reserved; void* invoke; struct BlockDescriptor* descriptor; };
static void noop_block_invoke(void* block, uint64_t arg) {}
static struct BlockDescriptor kBlockDesc = { 0, sizeof(struct GlobalBlock) };
static struct GlobalBlock kNoopBlock = { NULL, (1 << 28) | (1 << 29), 0, (void*)noop_block_invoke, &kBlockDesc };
static id g_manager = NULL;
static bool g_hooked_send = false;
static bool auto_discover_host(uint16_t port, char* out_ip, size_t out_len) {
    struct ifaddrs* ifap = NULL;
    if (getifaddrs(&ifap) != 0 || !ifap) return false;
    uint32_t local_ip = 0, netmask = 0;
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
        struct sockaddr_in dst = {0};
        dst.sin_family = AF_INET;
        dst.sin_port = htons(port);
        dst.sin_addr.s_addr = htonl(target);
        sendto(sock, probe, sizeof(probe), 0, (struct sockaddr*)&dst, sizeof(dst));
    }
    fd_set rfds; FD_ZERO(&rfds); FD_SET(sock, &rfds);
    struct timeval tv = { 0, 350000 };
    bool found = false;
    if (select(sock + 1, &rfds, NULL, NULL, &tv) > 0) {
        uint8_t resp[64]; struct sockaddr_in src; socklen_t slen = sizeof(src);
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
    if (!kNoopBlock.isa) kNoopBlock.isa = dlsym(rtld, "_NSConcreteGlobalBlock");

    void* citra = dlopen("@rpath/Citra.framework/Citra", RTLD_NOLOAD);
    if (citra) {
        void* sym = dlsym(citra, "_ZN7Network13GetRoomMemberEv");
        Dl_info info;
        if (sym && dladdr(sym, &info) && info.dli_fbase) *((uint8_t*)info.dli_fbase + 0x1162780) = 1;
        if (!g_hooked_send) {
            p_GetRoomMember = sym;
            p_lock = (lock_t)dlsym(rtld, "_ZNSt3__119__shared_weak_count4lockEv");
            p_release_weak = (release_weak_t)dlsym(rtld, "_ZNSt3__119__shared_weak_count14__release_weakEv");
            p_GetState = (GetState_t)dlsym(citra, "_ZNK7Network10RoomMember8GetStateEv");
            p_SendWifiPacket = (SendWifiPacket_t)dlsym(citra, "_ZN7Network10RoomMember14SendWifiPacketERKNS_10WifiPacketE");
            void* send_fn = dlsym(citra, "_ZN7Service3NWM10SendPacketERN7Network10WifiPacketE");
            void* sub = dlopen("@rpath/CydiaSubstrate.framework/CydiaSubstrate", RTLD_NOLOAD);
            MSHookFunction_t p_MSHookFunction = (MSHookFunction_t)dlsym(sub ? sub : rtld, "MSHookFunction");
            if (send_fn && p_MSHookFunction && p_GetRoomMember && p_lock && p_GetState && p_SendWifiPacket) {
                p_MSHookFunction(send_fn, (void*)hooked_SendPacket, &orig_SendPacket);
                g_hooked_send = true;
            }
        }
    }

    const uint32_t kUTF8 = 0x08000100;
    Class udClass = p_objc_getClass("NSUserDefaults");
    if (udClass) {
        id stdDefaults = ((id (*)(id, SEL))p_objc_msgSend)(udClass, p_sel_registerName("standardUserDefaults"));
        if (stdDefaults) {
            SEL setObjSel = p_sel_registerName("setObject:forKey:");
            CFStringRef dummyUrl = p_CFStringCreateWithCString(NULL, "https://citra-emu.org", kUTF8);
            ((void (*)(id, SEL, CFStringRef, CFStringRef))p_objc_msgSend)(stdDefaults, setObjSel, dummyUrl, p_CFStringCreateWithCString(NULL, "ManicEMU.webAPIURL", kUTF8));
            ((void (*)(id, SEL, CFStringRef, CFStringRef))p_objc_msgSend)(stdDefaults, setObjSel, dummyUrl, p_CFStringCreateWithCString(NULL, "web_api_url", kUTF8));
        }
    }

    Class mmClass = p_objc_getClass("MultiplayerManager");
    Class nrClass = p_objc_getClass("NetworkRoom");
    if (mmClass && nrClass && kNoopBlock.isa) {
        SEL respSel = p_sel_registerName("respondsToSelector:");
        if (!g_manager) {
            SEL sharedSel = p_sel_registerName("shared"), sharedInstSel = p_sel_registerName("sharedInstance");
            if (((bool (*)(id, SEL, SEL))p_objc_msgSend)(mmClass, respSel, sharedSel)) g_manager = ((id (*)(id, SEL))p_objc_msgSend)(mmClass, sharedSel);
            else if (((bool (*)(id, SEL, SEL))p_objc_msgSend)(mmClass, respSel, sharedInstSel)) g_manager = ((id (*)(id, SEL))p_objc_msgSend)(mmClass, sharedInstSel);
            else g_manager = ((id (*)(id, SEL))p_objc_msgSend)(((id (*)(id, SEL))p_objc_msgSend)(mmClass, p_sel_registerName("alloc")), p_sel_registerName("init"));
        }
        if (g_manager) {
            SEL stateSel = p_sel_registerName("state");
            uint64_t state = ((bool (*)(id, SEL, SEL))p_objc_msgSend)(g_manager, respSel, stateSel) ? ((uint64_t (*)(id, SEL))p_objc_msgSend)(g_manager, stateSel) : 0;
            if (state >= 3) return;
            if (state <= 1) {
                char host_ip[64] = {0}, username[32];
                if (!auto_discover_host(24872, host_ip, sizeof(host_ip))) {
                    if (p_dispatch_after_f && p_dispatch_time && main_q) p_dispatch_after_f(p_dispatch_time(0, 3000000000LL), main_q, NULL, attempt_connect);
                    return;
                }
                snprintf(username, sizeof(username), "Player_%u", 1000 + (arc4random() % 9000));
                id room = ((id (*)(id, SEL, CFStringRef, CFStringRef, CFStringRef, CFStringRef, uint16_t, bool, int64_t, int64_t))p_objc_msgSend)(
                    ((id (*)(id, SEL))p_objc_msgSend)(nrClass, p_sel_registerName("alloc")),
                    p_sel_registerName("initWithName:details:ip:gameName:port:hasPassword:maxPlayers:numberOfPlayers:"),
                    p_CFStringCreateWithCString(NULL, "AzaharLAN", kUTF8), p_CFStringCreateWithCString(NULL, "Local", kUTF8),
                    p_CFStringCreateWithCString(NULL, host_ip, kUTF8), p_CFStringCreateWithCString(NULL, "3DS Game", kUTF8),
                    (uint16_t)24872, false, (int64_t)4, (int64_t)1
                );
                ((connect_msgSend_t)p_objc_msgSend)(g_manager, p_sel_registerName("connect:withUsername:andPassword:withErrorChange:withStateChange:"),
                    room, p_CFStringCreateWithCString(NULL, username, kUTF8), p_CFStringCreateWithCString(NULL, "", kUTF8), (id)&kNoopBlock, (id)&kNoopBlock);
            }
        }
    }
    if (p_dispatch_after_f && p_dispatch_time && main_q) p_dispatch_after_f(p_dispatch_time(0, 3000000000LL), main_q, NULL, attempt_connect);
}

__attribute__((constructor))
static void init_bridge(void) {
    void* rtld = dlopen(NULL, RTLD_NOW);
    dispatch_after_f_t p_dispatch_after_f = (dispatch_after_f_t)dlsym(rtld, "dispatch_after_f");
    dispatch_time_t_fn p_dispatch_time = (dispatch_time_t_fn)dlsym(rtld, "dispatch_time");
    dispatch_queue_t main_q = (dispatch_queue_t)dlsym(rtld, "_dispatch_main_q");
    if (p_dispatch_after_f && p_dispatch_time && main_q) p_dispatch_after_f(p_dispatch_time(0, 4000000000LL), main_q, NULL, attempt_connect);
}
