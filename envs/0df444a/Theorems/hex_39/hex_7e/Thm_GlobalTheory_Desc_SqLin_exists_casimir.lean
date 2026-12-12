-- Prove2me | Theorems.hex_39.hex_7e.Thm_GlobalTheory_Desc_SqLin_exists_casimir
-- name    : GlobalTheory.Desc.SqLin.exists_casimir
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:00:35.41101+00:00
-- url     : https://prove2.me/theorems/397e0447-d615-5552-9395-5b0478a059f3
-- title:
--   Sq Lin: exists casimir
-- statement:
--   The Sq Lin construction uses the exists casimir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitEqPositiveSquaresTimesSelfAdjoint.lean#L11-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitEqPositiveSquaresTimesSelfAdjoint.lean#L11-L47

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_c1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitEqPositiveSquaresTimesSelfAdjoint
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.SqLin
variable {A : Type} [CommRing A] [Algebra ℚ A] [Module.Finite ℚ A]

theorem GlobalTheory.Desc.SqLin.exists_casimir (τ : A →ₗ[ℚ] ℚ) (y : A) (hy : ∀ a, a ≠ 0 → 0 < τ (y * a ^ 2)) :
    ∃ (r : ℕ) (c : Fin r → ℚ) (e : Fin r → A), (∀ i, 0 < c i) ∧
      (∀ a, (∀ i, e i * a = 0) → a = 0) ∧
      ∀ a, τ (y * (∑ i, c i • e i ^ 2) * a) = LinearMap.trace ℚ A (LinearMap.mulLeft ℚ a) := by sorry
