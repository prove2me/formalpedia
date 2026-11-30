-- Prove2me | solution 1 for GlobalTheory.T.quasiperiodic_difference_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:12.026784+00:00
-- url     : https://prove2.me/submissions/3b5375e2-4ee6-421a-acbd-4f1dc9d4c254

import Mathlib
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceHolomorphic
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_7d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceHolomorphicStatement
import Theorems.hex_0e.hex_93.Thm_GlobalTheory_coef_mul_ch_sub_one_eq_of_translate_diff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (f₁ f₂ : Pt E g → ℂ) (w₁ w₂ : E → Fin g → ℂ), IsOpen U → DifferentiableOn ℂ f₁ (cov U g) → DifferentiableOn ℂ f₂ (cov U g) → (∀ P ∈ cov U g, ∀ i : Fin g, f₁ (P.1, P.2 + Pi.single i 1) = f₁ P) → (∀ P ∈ cov U g, ∀ i : Fin g, f₂ (P.1, P.2 + Pi.single i 1) = f₂ P) → (∀ P ∈ cov U g, f₁ (P.1, P.2 + w₂ P.1) - f₁ P = f₂ (P.1, P.2 + w₁ P.1) - f₂ P) → ∀ b ∈ U, ∀ n : Fin g → ℤ, coef f₁ n b * (ch n (w₂ b) - 1) = coef f₂ n b * (ch n (w₁ b) - 1) := by
  first | exact @GlobalTheory.coef_mul_ch_sub_one_eq_of_translate_diff | exact GlobalTheory.coef_mul_ch_sub_one_eq_of_translate_diff | (intros; apply GlobalTheory.coef_mul_ch_sub_one_eq_of_translate_diff <;> assumption)
end _root_.GlobalTheory.T
