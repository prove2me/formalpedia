-- Prove2me | solution 1 for martingalePart_add
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:06:07.149621+00:00
-- url     : https://prove2.me/submissions/fff1eeaa-2895-42d5-b7aa-b57d9c3a26de

import Definitions.hex_d1.hex_94.Def_SourceProof_af9104af6305f3d9e12cd0fe
import Definitions.hex_cf.hex_0e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F006

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh


theorem solution {ι Ω E : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure Ω} {S₁ S₂ : ι → Ω → E} {𝓕 : Filtration ι mΩ}
    (hS₁ : ∀ t, Integrable (S₁ t) P) (hS₂ : ∀ t, Integrable (S₂ t) P) (t : ι) :
    martingalePart (S₁ + S₂) 𝓕 P t =ᵐ[P] martingalePart S₁ 𝓕 P t + martingalePart S₂ 𝓕 P t := by
  first
  | exact Prove2MeSourceProof.h_af9104af6305f3d9e12cd0fe
  | apply Prove2MeSourceProof.h_af9104af6305f3d9e12cd0fe <;> assumption
