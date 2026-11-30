-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.integral_real_ofNat_apply_self
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:39:03.597482+00:00
-- url     : https://prove2.me/submissions/888015e2-922f-4e7a-a084-e5867936e2d3

import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Theorems.hex_f1.hex_b8.Thm_ProbabilityTheory_SimpleProcess_integral_real_ofNat_apply
open MeasureTheory Finset Filter ContinuousLinearMap
open scoped ENNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E] [mE : MeasurableSpace E]
variable [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
variable {𝓕 : Filtration ι mΩ}
attribute [local measurability]
  measurableSet_predictable_singleton_bot_prod
  measurableSet_predictable_Ioi_prod
  measurableSet_predictable_Ioc_prod
namespace ElementaryPredictableSet
end ElementaryPredictableSet
open ProbabilityTheory.SimpleProcess
section Module
end Module
section ToFun
end ToFun
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {B : E →L[ℝ] F →L[ℝ] G}
theorem solution {𝓕 : Filtration ℕ mΩ} (W : ℕ → Ω → ℝ) (n : ℕ)
    (hW0 : Measurable[𝓕 0] (W 0)) (hW : ∀ k < n, Measurable[𝓕 k] (W (k + 1)))
    {C : ℝ} (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C)
    (X : ℕ → Ω → ℝ) (ω : Ω) :
    (SimpleProcess.ofNat W n hW0 hW hC ● X) n ω =
      ∑ k ∈ range n, W (k + 1) ω * (X (k + 1) ω - X k ω) := by
  rw [integral_real_ofNat_apply, sum_filter_of_ne]
  grind
