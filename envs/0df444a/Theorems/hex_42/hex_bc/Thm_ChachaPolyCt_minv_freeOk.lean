-- Prove2me | Theorems.hex_42.hex_bc.Thm_ChachaPolyCt_minv_freeOk
-- name    : ChachaPolyCt.minv_freeOk
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T10:46:52.603798+00:00
-- url     : https://prove2.me/theorems/42bc7246-0dfb-53d1-a6b4-44f1178bd2f2
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — free(ptr) as a constant-time call over MInv
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's free(ptr) in the driver meets the `free` contract of `HeapOk_v2` for the concrete representation `MInv` (bundle `Def_ChachaPolyCt_MInv`).
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapFreeOk (kernelProgram k) MInv`: for every environment `env`, a `CtCall` whose precondition is `HeapCallPre MInv env p` (the representation holds, the caller's secret memory lies in live blocks or `env.others`, `x0` and `x30` are public, and the stack clauses hold) with the clause's own argument and credit conditions. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces, and at the return agree outside `heapSecOut` (the caller's secrets, the caller-saved registers except `x0`, and the stack below the entry `sp`); each run satisfies `HeapCallPost` and the clause's postcondition. The call at `freeAddr` with `x0` the live block `e` at index `idx` (holding no secret) returns, the block's bytes may change and it is released, and `MInv` holds again with `e` removed from the live list and its physical, mapping and byte costs refunded.
--
--   With `ChachaPolyCt.minv_init`, `ChachaPolyCt.minv_frame` and its five siblings, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's free(ptr) as a constant-time call over the representation MInv (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_af.hex_4e.Def_ChachaPolyCt_MInv

open ChachaPolyCt

theorem ChachaPolyCt.minv_freeOk :
    ∀ k, KernelOk k → HeapFreeOk (kernelProgram k) MInv := by
  sorry
