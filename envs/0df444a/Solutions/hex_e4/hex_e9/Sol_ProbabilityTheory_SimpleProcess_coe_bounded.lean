-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.coe_bounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:28:23.945653+00:00
-- url     : https://prove2.me/submissions/e34f9ad6-74fe-45a0-abcc-38e1ed484677

import Definitions.hex_0c.hex_c7.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F004
import Theorems.hex_3c.hex_54.Thm_ProbabilityTheory_SimpleProcess_apply_eq
import Theorems.hex_c9.hex_7b.Thm_ProbabilityTheory_SimpleProcess_valueBot_le_valueBotBound
import Theorems.hex_1e.hex_74.Thm_ProbabilityTheory_SimpleProcess_value_le_valueBound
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
theorem solution (V : SimpleProcess E 𝓕) :
    ∃ C : ℝ, ∀ i : ι, ∀ ω : Ω, ‖⇑V i ω‖ ≤ C := by
  use V.valueBotBound + #V.value.support • V.valueBound
  intro i ω
  rw [ProbabilityTheory.SimpleProcess.apply_eq]
  grw [norm_add_le, Finsupp.sum, norm_sum_le, norm_indicator_le_norm_self,
    V.valueBot_le_valueBotBound, Finset.sum_le_card_nsmul]
  · intro p hp
    grw [norm_indicator_le_norm_self, V.value_le_valueBound]
