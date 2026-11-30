-- Prove2me | solution 1 for GlobalTheory.T.integral_coprime_sum_unfold_to_unitStrip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:15:01.183199+00:00
-- url     : https://prove2.me/submissions/713890ae-f8a5-463e-a69e-b25dd5bc1d40

import Mathlib
import Definitions.hex_8e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralCoprimeSumUnfoldToUnitStrip
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_da.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralCoprimeSumUnfoldToUnitStripStatement
import Theorems.hex_f0.hex_3a.Thm_GlobalTheory_EisM_unfold_strip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : ℕ) (ρ : ℍ → ℝ) (Ψ : ℍ → ℂ) (W : ℤ × ℤ → ℍ → ℂ), Wt L ρ → IntegrableOn Ψ strip → AEStronglyMeasurable Ψ → (∀ γ : SL(2, ℤ), (L : ℤ) ∣ γ 1 0 → ∀ τ, Ψ (γ • τ) = W (γ 1 0, γ 1 1) τ) → ∫ τ : ℍ, (ρ τ : ℂ) * ∑' x : {x : ℤ × ℤ // IsCoprime x.1 x.2 ∧ (L : ℤ) ∣ x.1}, W x.1 τ = ∫ τ in strip, Ψ τ := by
  first | exact @GlobalTheory.EisM.unfold_strip | exact GlobalTheory.EisM.unfold_strip | (intros; apply GlobalTheory.EisM.unfold_strip <;> assumption)
end _root_.GlobalTheory.T
