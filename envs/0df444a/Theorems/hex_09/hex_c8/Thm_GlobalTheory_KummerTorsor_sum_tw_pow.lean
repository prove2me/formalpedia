-- Prove2me | Theorems.hex_09.hex_c8.Thm_GlobalTheory_KummerTorsor_sum_tw_pow
-- name    : GlobalTheory.KummerTorsor.sum_tw_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:17.392206+00:00
-- url     : https://prove2.me/theorems/09c8b97c-45e8-5f4d-8a21-a6547ef199da
-- title:
--   Kummer Torsor: sum tw pow
-- statement:
--   The Kummer Torsor construction uses the sum tw pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L202-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L202-L214

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)

theorem GlobalTheory.KummerTorsor.sum_tw_pow (ζ : B) (hζ : ζ ^ (n + 1) = 1)
    (hk : ∀ k : ℕ, 0 < k → k < n + 1 → IsUnit (1 - ζ ^ k)) (j : ℕ) (hj : j < n + 1) :
    ∑ h : Multiplicative (ZMod (n + 1)), tw ζ (-h.toAdd) ^ j = if j = 0 then ((n + 1 : ℕ) : B) else 0 := by sorry
