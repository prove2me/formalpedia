-- Prove2me | solution 1 for GlobalTheory.T.fundamental_domain_flow_integral_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:32:54.902533+00:00
-- url     : https://prove2.me/submissions/15e05f0e-ca7c-4919-be76-ca4f0c58fb19

import Mathlib
import Definitions.hex_ef.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainFlowIntegralIdentity
import Mathlib
import Definitions.hex_74.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainFlowIntegralIdentityStatement
import Theorems.hex_d5.hex_d1.Thm_GlobalTheory_RightTranslationL2Continuity_tendsto_eLpNorm_mul_right_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {H : Type} [inst : Group H] [inst_1 : TopologicalSpace H] [inst_2 : IsTopologicalGroup H] [inst_3 : LocallyCompactSpace H] [inst_4 : SecondCountableTopology H] [inst_5 : T2Space H] [inst_6 : MeasurableSpace H] [inst_7 : BorelSpace H] (μ : Measure H) [inst_8 : μ.IsHaarMeasure] (Γ : Subgroup H) [inst_9 : Countable Γ] (𝓕 : Set H), IsFundamentalDomain Γ 𝓕 μ → ∀ (γ : Multiplicative ℝ →* H), Continuous γ → ∀ (f₁ : H → ℂ), Continuous f₁ → (∀ g ∈ Γ, ∀ x, f₁ (g * x) = f₁ x) → IntegrableOn (fun x => ‖f₁ x‖ ^ 2) 𝓕 μ → Tendsto (fun s : ℝ => eLpNorm (fun x => f₁ (x * γ (Multiplicative.ofAdd s)) - f₁ x) 2 (μ.restrict 𝓕)) (𝓝 0) (𝓝 0) := by
  first | exact @GlobalTheory.RightTranslationL2Continuity.tendsto_eLpNorm_mul_right_sub | exact GlobalTheory.RightTranslationL2Continuity.tendsto_eLpNorm_mul_right_sub | (intros; apply GlobalTheory.RightTranslationL2Continuity.tendsto_eLpNorm_mul_right_sub <;> assumption)
end _root_.GlobalTheory.T
