-- Prove2me | Theorems.hex_30.hex_df.Thm_ChachaPolyCt_heapReach_mallocOk
-- name    : ChachaPolyCt.heapReach_mallocOk
-- status  : Disproved
-- author  : @dbenbenn
-- created : 2026-12-13T16:49:03.93327+00:00
-- url     : https://prove2.me/theorems/30dfa6ac-6c4d-506b-b33b-d85ec17b817e
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M1 step — malloc over the allocator's reachable states
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's `malloc` in the driver meets `HeapOk`'s `malloc` contract when the representation is the allocator's reachable states.
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapMallocOk (kernelProgram k) (HeapReach (kernelProgram k))`: this is the `malloc` field of `HeapOk` with `Inv := HeapReach (kernelProgram k)`. For every environment `env`, the call at `mallocAddr` is a `CtCall`. Its precondition is `HeapCallPre` (the representation holds, the caller's secret memory lies in live blocks or `env.others`, `x0` and `x30` are public, and the stack clauses hold), together with `x0 = req`, `1 ≤ req ≤ R` and the request's physical, mapping and byte costs within the credits `b`, `n`, `t`. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces. At the return they agree outside `heapSecOut` (the caller's secrets, the caller-saved registers except `x0`, and the stack below the entry `sp`). Each run satisfies `HeapCallPost` with no extra footprint, and the returned `x0` is a `FreshBlock` of `req` bytes. The representation holds again with the block appended to the live list and each credit reduced by the request's cost.
--
--   M1 follows from this statement and its five siblings `ChachaPolyCt.heapReach_callocOk`, `…_realloc_nullOk`, `…_reallocOk`, `…_free_nullOk`, `…_freeOk`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's malloc(req) as a constant-time call over the allocator's reachable states (a step of the proof of ChachaPolyCt.exists_heapOk)

import Definitions.hex_ca.hex_c2.Def_ChachaPolyCt_HeapReach

open ChachaPolyCt

theorem ChachaPolyCt.heapReach_mallocOk :
    ∀ k, KernelOk k → HeapMallocOk (kernelProgram k) (HeapReach (kernelProgram k)) := by
  sorry
