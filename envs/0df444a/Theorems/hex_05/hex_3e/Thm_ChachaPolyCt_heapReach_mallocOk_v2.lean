-- Prove2me | Theorems.hex_05.hex_3e.Thm_ChachaPolyCt_heapReach_mallocOk_v2
-- name    : ChachaPolyCt.heapReach_mallocOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:24:08.370844+00:00
-- url     : https://prove2.me/theorems/053e0ce8-db3d-5039-8193-4ecb763fce07
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M1 step — malloc over the allocator's reachable states
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's `malloc` in the driver meets `HeapOk_v2`'s `malloc` contract when the representation is the allocator's reachable states.
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapMallocOk (kernelProgram k) (HeapReach_v2 (kernelProgram k))`: this is the `malloc` field of `HeapOk_v2` with `Inv := HeapReach_v2 (kernelProgram k)`. For every environment `env`, the call at `mallocAddr` is a `CtCall`. Its precondition is `HeapCallPre` (the representation holds, the caller's secret memory lies in live blocks or `env.others`, `x0` and `x30` are public, and the stack clauses hold), together with `x0 = req`, `1 ≤ req ≤ R` and the request's physical, mapping and byte costs within the credits `b`, `n`, `t`. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces. At the return they agree outside `heapSecOut` (the caller's secrets, the caller-saved registers except `x0`, and the stack below the entry `sp`). Each run satisfies `HeapCallPost` with no extra footprint, and the returned `x0` is a `FreshBlock` of `req` bytes. The representation holds again with the block appended to the live list and each credit reduced by the request's cost.
--
--   M1 follows from this statement and its five siblings `ChachaPolyCt.heapReach_callocOk_v2`, `…_realloc_nullOk`, `…_reallocOk`, `…_free_nullOk`, `…_freeOk`.
--
--   It replaces `ChachaPolyCt.heapReach_mallocOk` (30dfa6ac). The allocator contract that statement states (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image; `HeapReach_v2` starts from it.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's malloc(req) as a constant-time call over the allocator's reachable states (a step of the proof of ChachaPolyCt.exists_heapOk) (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_bb.hex_23.Def_ChachaPolyCt_HeapReach_v2

open ChachaPolyCt

theorem ChachaPolyCt.heapReach_mallocOk_v2 :
    ∀ k, KernelOk k → HeapMallocOk (kernelProgram k) (HeapReach_v2 (kernelProgram k)) := by
  sorry
