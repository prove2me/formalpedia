-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.coe_comp
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:18:48.905302+00:00
-- url     : https://prove2.me/submissions/83a05235-ecbb-4177-8117-8fc0e3f3ca14

import Definitions.hex_82.hex_75.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F007
import Theorems.hex_19.hex_52.Thm_ProbabilityTheory_SimpleProcess_coe_map_u2082__p2m_d77818f1ab0d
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
variable [SecondCountableTopology (F →L[ℝ] G)]
variable [SecondCountableTopology (E →L[ℝ] F)]
variable [SecondCountableTopology (E →L[ℝ] G)]
omit mE [SecondCountableTopology E]
theorem solution (V : SimpleProcess (F →L[ℝ] G) 𝓕) (W : SimpleProcess (E →L[ℝ] F) 𝓕) :
   ⇑(V.comp W) = fun i ω ↦ ⇑V i ω ∘L ⇑W i ω := by
  simp [ProbabilityTheory.SimpleProcess.comp]
