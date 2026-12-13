-- Prove2me | Theorems.hex_28.hex_73.Thm_ChachaPolyCt_heapReach_realloc_nullOk
-- name    : ChachaPolyCt.heapReach_realloc_nullOk
-- status  : Disproved
-- author  : @dbenbenn
-- created : 2026-12-13T16:49:04.55914+00:00
-- url     : https://prove2.me/theorems/28735dc8-dc28-5742-b9f8-7b5ab9424392
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M1 step — realloc(NULL, req) over the allocator's reachable states
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's `realloc` with a null pointer, in the driver, meets `HeapOk`'s `realloc_null` contract when the representation is the allocator's reachable states.
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapReallocNullOk (kernelProgram k) (HeapReach (kernelProgram k))`: this is the `realloc_null` field of `HeapOk` with `Inv := HeapReach (kernelProgram k)`. For every environment `env`, the call at `reallocAddr` is a `CtCall`. Its precondition is `HeapCallPre`, together with `x0 = 0` and a public `x1 = req`, `1 ≤ req ≤ R` and the request's costs within the credits. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces. At the return they agree outside `heapSecOut`. Each run satisfies `HeapCallPost` with no extra footprint, and the returned `x0` is a `FreshBlock` of `req` bytes. The representation holds again with the block appended and each credit reduced by the request's cost.
--
--   M1 follows from this statement and its five siblings `ChachaPolyCt.heapReach_mallocOk`, `…_callocOk`, `…_reallocOk`, `…_free_nullOk`, `…_freeOk`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's realloc(NULL, req) as a constant-time call over the allocator's reachable states (a step of the proof of ChachaPolyCt.exists_heapOk)

import Definitions.hex_ca.hex_c2.Def_ChachaPolyCt_HeapReach

open ChachaPolyCt

theorem ChachaPolyCt.heapReach_realloc_nullOk :
    ∀ k, KernelOk k → HeapReallocNullOk (kernelProgram k) (HeapReach (kernelProgram k)) := by
  sorry
