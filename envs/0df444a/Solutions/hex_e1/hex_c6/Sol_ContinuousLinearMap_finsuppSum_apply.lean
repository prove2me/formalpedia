-- Prove2me | solution 1 for ContinuousLinearMap.finsuppSum_apply
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:23:01.844136+00:00
-- url     : https://prove2.me/submissions/4bd31732-4fc3-4348-80f0-31145753ca9b

import Definitions.hex_84.hex_bb.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F002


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

open ProbabilityTheory.SimpleProcess

section Module

end Module

section ToFun

end ToFun

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
theorem solution {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {σ₁₂ : R₁ →+* R₂} {M₁ : Type*} [TopologicalSpace M₁] [AddCommMonoid M₁] {M₂ : Type*}
    [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂] [ContinuousAdd M₂]
    {ι A : Type*} [Zero A] (g : ι →₀ A) (f : ι → A → M₁ →SL[σ₁₂] M₂) (b : M₁) :
    g.sum f b = g.sum fun i a ↦ f i a b :=
  sum_apply _ _ _
