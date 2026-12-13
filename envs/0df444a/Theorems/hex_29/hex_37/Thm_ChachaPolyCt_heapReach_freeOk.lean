-- Prove2me | Theorems.hex_29.hex_37.Thm_ChachaPolyCt_heapReach_freeOk
-- name    : ChachaPolyCt.heapReach_freeOk
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-13T16:49:04.632651+00:00
-- url     : https://prove2.me/theorems/2937b068-824f-54df-aebb-2075da0fb3b4
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M1 step — free(ptr) over the allocator's reachable states
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's `free` of a live block, in the driver, meets `HeapOk`'s `free` contract when the representation is the allocator's reachable states.
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapFreeOk (kernelProgram k) (HeapReach (kernelProgram k))`: this is the `free` field of `HeapOk` with `Inv := HeapReach (kernelProgram k)`. For every environment `env`, the call at `freeAddr` is a `CtCall`. Its precondition is `HeapCallPre` together with `x0 = e.1` for the live block `e` at index `idx` of the live list, which holds no secret byte. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces. At the return they agree outside `heapSecOut`. Each run satisfies `HeapCallPost` with the block as both extra footprint and released block. The representation holds again with the block removed from the live list and its physical, mapping and byte costs refunded.
--
--   M1 follows from this statement and its five siblings `ChachaPolyCt.heapReach_mallocOk`, `…_callocOk`, `…_realloc_nullOk`, `…_reallocOk`, `…_free_nullOk`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's free(ptr) as a constant-time call over the allocator's reachable states (a step of the proof of ChachaPolyCt.exists_heapOk)

import Definitions.hex_ca.hex_c2.Def_ChachaPolyCt_HeapReach

open ChachaPolyCt

theorem ChachaPolyCt.heapReach_freeOk :
    ∀ k, KernelOk k → HeapFreeOk (kernelProgram k) (HeapReach (kernelProgram k)) := by
  sorry
