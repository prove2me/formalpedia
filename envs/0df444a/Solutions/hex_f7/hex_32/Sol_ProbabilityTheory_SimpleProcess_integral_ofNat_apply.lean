-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.integral_ofNat_apply
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:24:37.333131+00:00
-- url     : https://prove2.me/submissions/a7b9543a-f37c-4521-8a6a-f0aecded3f95

import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Theorems.hex_a0.hex_2e.Thm_ProbabilityTheory_SimpleProcess_integral_ofNat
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
theorem solution {𝓕 : Filtration ℕ mΩ} (W : ℕ → Ω → E) (n : ℕ)
    (hW0 : Measurable[𝓕 0] (W 0)) (hW : ∀ k < n, Measurable[𝓕 k] (W (k + 1)))
    {C : ℝ} (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C)
    (X : ℕ → Ω → F) (i : ℕ) (ω : Ω) :
    (SimpleProcess.ofNat W n hW0 hW hC ●[B] X) i ω =
      ∑ k ∈ range n with k < i, B (W (k + 1) ω) (X (k + 1) ω - X k ω) := by
  simp only [integral_ofNat, sum_filter]
  congr with k
  split_ifs with hki
  · simp [hki, min_eq_left hki.le]
  · rw [min_eq_right (by grind), min_eq_right (by grind)]
    simp
