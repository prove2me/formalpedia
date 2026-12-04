-- Prove2me | Theorems.hex_09.hex_ce.Thm_ChachaPolyKopen_ML_loop_kop
-- name    : ChachaPolyKopen.ML.loop_kop
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T12:44:45.585514+00:00
-- url     : https://prove2.me/theorems/09ce6d35-50f4-5d5d-b1d1-9b5f6b6e1bcd
-- title:
--   ChachaPolyKopen.ML.loop_kop: intermediate lemma of Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPolyKopen.ML`, with `open Arm64 Arm64.Obj ChachaPolyFw ChachaPolyBoringssl Poly1305Boringssl ChachaPolyKern`):
--
--   ```lean
--   theorem loop_kop (c : Ctx) (hc : Hyp c) {k H : Nat} (hk16 : k % 16 = 0) {Q : State → Prop}
--       (KX : ∀ s', XInv c k H s' → Reach c.cpu c.p s' Q) :
--       ∀ n : Nat, ∀ d h e6 e7 s, Bod e6 e7 ≤ n → AInv c k d h e6 e7 s → AAr c k H d h e6 e7 →
--         Reach c.cpu c.p s Q
--   ```
--
--   **Definitions.** The statement is written with `ChachaPolyFw.Reach`, `ChachaPolyKopen.Ctx`, `ChachaPolyKopen.Hyp`, `ChachaPolyKopen.Ctx.p`, `ChachaPolyKopen.ML.AAr`, `ChachaPolyKopen.ML.AInv`, `ChachaPolyKopen.ML.Bod` and `ChachaPolyKopen.ML.XInv` (definitions bundle `Kop000` of this split).
--
--   **Used by.** The proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open` of this split imports it.
-- source:
--   the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize), Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2; after the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_9c.hex_b9.Def_Kop000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace ChachaPolyKopen.ML

open Arm64 Arm64.Obj ChachaPolyFw ChachaPolyBoringssl Poly1305Boringssl ChachaPolyKern

theorem loop_kop (c : Ctx) (hc : Hyp c) {k H : Nat} (hk16 : k % 16 = 0) {Q : State → Prop}
    (KX : ∀ s', XInv c k H s' → Reach c.cpu c.p s' Q) :
    ∀ n : Nat, ∀ d h e6 e7 s, Bod e6 e7 ≤ n → AInv c k d h e6 e7 s → AAr c k H d h e6 e7 →
      Reach c.cpu c.p s Q := by
  sorry

end ChachaPolyKopen.ML
end
