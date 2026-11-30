-- Prove2me | Theorems.hex_3a.hex_90.Thm_GlobalTheory_HermitianSignatureForms_bound_neg
-- name    : GlobalTheory.HermitianSignatureForms.bound_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:09:25.891134+00:00
-- url     : https://prove2.me/theorems/3a901159-8d6e-519d-8f5f-e1828bcfde0d
-- title:
--   Hermitian Signature Forms: bound neg
-- statement:
--   The Hermitian Signature Forms construction uses the bound neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L113-L121

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HermitianSignatureForms
variable {n : ℕ}

theorem GlobalTheory.HermitianSignatureForms.bound_neg (H : Matrix (Fin n) (Fin n) ℂ) (hneg : ∀ x, x ≠ 0 → (S H x x).re < 0) :
    ∃ K : ℝ, ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (s : ℝ), 0 ≤ s → Yᴴ * H * Y = (s : ℂ) • H →
      ∀ a b, ‖Y a b‖ ≤ K * √s := by sorry
