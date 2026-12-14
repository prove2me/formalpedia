-- Prove2me | Theorems.hex_0b.hex_52.Thm_ChachaPolyCt_heapReach_free_nullOk_v2
-- name    : ChachaPolyCt.heapReach_free_nullOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:23:59.38143+00:00
-- url     : https://prove2.me/theorems/0b5200c2-9df9-5aef-8773-4ea18a27a884
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M1 step — free(NULL) over the allocator's reachable states
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's `free` with a null pointer, in the driver, meets `HeapOk_v2`'s `free_null` contract when the representation is the allocator's reachable states.
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapFreeNullOk (kernelProgram k) (HeapReach_v2 (kernelProgram k))`: this is the `free_null` field of `HeapOk_v2` with `Inv := HeapReach_v2 (kernelProgram k)`. For every environment `env`, the call at `freeAddr` is a `CtCall`. Its precondition is `HeapCallPre` together with `x0 = 0`. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces. At the return they agree outside `heapSecOut`. Each run satisfies `HeapCallPost` with no extra footprint, and the representation holds again with the same indices.
--
--   M1 follows from this statement and its five siblings `ChachaPolyCt.heapReach_mallocOk_v2`, `…_callocOk`, `…_realloc_nullOk`, `…_reallocOk`, `…_freeOk`.
--
--   It replaces `ChachaPolyCt.heapReach_free_nullOk` (c8b2e7d3). The allocator contract that statement states (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image; `HeapReach_v2` starts from it.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's free(NULL) as a constant-time call over the allocator's reachable states (a step of the proof of ChachaPolyCt.exists_heapOk) (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_bb.hex_23.Def_ChachaPolyCt_HeapReach_v2

open ChachaPolyCt

theorem ChachaPolyCt.heapReach_free_nullOk_v2 :
    ∀ k, KernelOk k → HeapFreeNullOk (kernelProgram k) (HeapReach_v2 (kernelProgram k)) := by
  sorry
