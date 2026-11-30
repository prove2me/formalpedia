-- Prove2me | solution 1 for ProbabilityTheory.ElementaryPredictableSet.indicator_empty
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:25:13.949913+00:00
-- url     : https://prove2.me/submissions/57b34c16-c662-4948-b586-aba96fbab456

import Definitions.hex_0c.hex_c7.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F004
import Definitions.hex_dc.hex_da.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F008


/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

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

namespace SimpleProcess

section Module

end Module

section ToFun

end ToFun

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

section Assoc

section Bilin

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J]

end Bilin

section Comp

variable [SecondCountableTopology (F →L[ℝ] G)]
variable [SecondCountableTopology (E →L[ℝ] F)]
variable [SecondCountableTopology (E →L[ℝ] G)]
omit mE [SecondCountableTopology E]

end Comp

section SMul

end SMul

end Assoc

end SimpleProcess

open ProbabilityTheory.ElementaryPredictableSet
theorem solution (e : E) : (ElementaryPredictableSet.empty 𝓕).indicator e = 0 := by
  ext <;> simp [ElementaryPredictableSet.indicator]
