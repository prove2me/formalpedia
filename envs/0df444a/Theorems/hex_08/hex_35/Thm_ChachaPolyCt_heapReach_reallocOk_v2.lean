-- Prove2me | Theorems.hex_08.hex_35.Thm_ChachaPolyCt_heapReach_reallocOk_v2
-- name    : ChachaPolyCt.heapReach_reallocOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:23:54.14016+00:00
-- url     : https://prove2.me/theorems/08358bb8-143a-5d5c-ad76-00cf446340e2
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M1 step — realloc(ptr, req) over the allocator's reachable states
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's `realloc` of a live block, in the driver, meets `HeapOk_v2`'s `realloc` contract when the representation is the allocator's reachable states.
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapReallocOk (kernelProgram k) (HeapReach_v2 (kernelProgram k))`: this is the `realloc` field of `HeapOk_v2` with `Inv := HeapReach_v2 (kernelProgram k)`. For every environment `env`, the call at `reallocAddr` is a `CtCall`. Its precondition is `HeapCallPre`, together with `x0 = e.1` for the live block `e` at index `idx` of the live list, which holds no secret byte. It also asks a public `x1 = req`, `1 ≤ req ≤ R`, and the request's costs within the credits, with four extra mapping credits. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces. At the return they agree outside `heapSecOut`. Each run satisfies `HeapCallPost` with the old block as both extra footprint and released block. The returned `x0` is a `FreshBlock` of `req` bytes apart from the other live blocks, holding the old block's first `min e.2 req` bytes. The representation holds again with the old block removed, the new one appended, the request's costs charged and the old block's refunded.
--
--   M1 follows from this statement and its five siblings `ChachaPolyCt.heapReach_mallocOk_v2`, `…_callocOk`, `…_realloc_nullOk`, `…_free_nullOk`, `…_freeOk`.
--
--   It replaces `ChachaPolyCt.heapReach_reallocOk` (b23abb94). The allocator contract that statement states (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image; `HeapReach_v2` starts from it.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's realloc(ptr, req) as a constant-time call over the allocator's reachable states (a step of the proof of ChachaPolyCt.exists_heapOk) (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_bb.hex_23.Def_ChachaPolyCt_HeapReach_v2

open ChachaPolyCt

theorem ChachaPolyCt.heapReach_reallocOk_v2 :
    ∀ k, KernelOk k → HeapReallocOk (kernelProgram k) (HeapReach_v2 (kernelProgram k)) := by
  sorry
