-- Prove2me | solution 1 for GlobalTheory.T.rightConv_eq_smul_of_inner_translates_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:43:07.626439+00:00
-- url     : https://prove2.me/submissions/91710221-58c2-4cfd-b44f-0e33c5392496

import Mathlib
import Definitions.hex_5c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RightConvEqSmulOfInnerTranslates
import Definitions.hex_86.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FubiniRightConvolutionBoundedContinuousStatement
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfAeFundamentalDomainOfLeftInvariantStatement
import Definitions.hex_22.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRightConvolutionBoundedIntegrableStatement
import Definitions.hex_ab.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RightConvEqSmulOfInnerTranslatesStatement
import Theorems.hex_85.hex_b4.Thm_GlobalTheory_rightConv_eq_smul_of_inner_translates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsHaarMeasure] (𝓕 : Set G), IsFundamentalDomain Γ 𝓕 μ → μ 𝓕 < ⊤ → ∀ {H : Subgroup G} (m : Measure H) [SFinite m] (α : H → ℂ), Integrable α m → ∀ (φ : G → ℂ), Continuous φ → ∀ B : ℝ, (∀ g, ‖φ g‖ ≤ B) → (∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x) → ∀ c : ℂ, (∀ h' : H, ∫ x in 𝓕, star (φ (x * (h' : G))) * (∫ h, α h * φ (x * (h : G)) ∂m) ∂μ = c * ∫ x in 𝓕, star (φ (x * (h' : G))) * φ x ∂μ) → ∀ x, ∫ h, α h * φ (x * (h : G)) ∂m = c * φ x := by
  first | exact @GlobalTheory.rightConv_eq_smul_of_inner_translates | exact GlobalTheory.rightConv_eq_smul_of_inner_translates | (intros; apply GlobalTheory.rightConv_eq_smul_of_inner_translates <;> assumption)
end _root_.GlobalTheory.T
