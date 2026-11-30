-- Prove2me | solution 1 for MeasureTheory.Submartingale.monotone_predictablePart_ae
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:06:01.028863+00:00
-- url     : https://prove2.me/submissions/217ad4d5-3d09-47b5-882f-065e96b9e0b0

import Definitions.hex_96.hex_47.Def_SourceProof_2d0d11b5f6681670644aa70c
import Definitions.hex_ef.hex_b4.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F005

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


theorem solution {ι Ω E : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [SuccOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E]
    [IsOrderedAddMonoid E] {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} (hs : Submartingale S 𝓕 P) :
    ∀ᵐ ω ∂P, Monotone (_root_.predictablePart S 𝓕 P · ω) := by
  first
  | exact Prove2MeSourceProof.h_2d0d11b5f6681670644aa70c
  | apply Prove2MeSourceProof.h_2d0d11b5f6681670644aa70c <;> assumption
