-- Prove2me | Theorems.hex_1d.hex_c0.Thm_ChachaPolyCt_minv_free_nullOk_v3
-- name    : ChachaPolyCt.minv_free_nullOk_v3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T19:33:12.200091+00:00
-- url     : https://prove2.me/theorems/1dc0b169-38c9-507c-8797-a1191746b4b5
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — free(NULL) as a constant-time call over MInv_v3
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's free(NULL) in the driver meets the `free_null` contract of `HeapOk_v2` for the concrete representation `MInv_v3` (bundle `Def_ChachaPolyCt_MInv_v3`).
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapFreeNullOk (kernelProgram k) MInv_v3`: for every environment `env`, a `CtCall` whose precondition is `HeapCallPre MInv_v3 env p` (the representation holds, the caller's secret memory lies in live blocks or `env.others`, `x0` and `x30` are public, and the stack clauses hold) with the clause's own argument and credit conditions. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces, and at the return agree outside `heapSecOut` (the caller's secrets, the caller-saved registers except `x0`, and the stack below the entry `sp`); each run satisfies `HeapCallPost` and the clause's postcondition. The call at `freeAddr` with `x0 = 0` returns, and `MInv_v3` holds again with the same indices.
--
--   With `ChachaPolyCt.minv_init_v3`, `ChachaPolyCt.minv_frame_v3` and its five siblings, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's free(NULL) as a constant-time call over the representation MInv_v3 (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3

open ChachaPolyCt

theorem ChachaPolyCt.minv_free_nullOk_v3 :
    ∀ k, KernelOk k → HeapFreeNullOk (kernelProgram k) MInv_v3 := by
  sorry
