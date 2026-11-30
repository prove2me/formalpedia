-- Prove2me | solution 1 for integrable_predictablePart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:02:38.473097+00:00
-- url     : https://prove2.me/submissions/db6d20b1-3b4d-42ed-b5b7-9ffdab7c78f3

import Definitions.hex_fe.hex_6e.Def_SourceProof_333d36903b4ea84f675d0573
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


theorem solution {ι Ω E : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    (t : ι) :
    Integrable (predictablePart S 𝓕 P t) P := by
  first
  | exact Prove2MeSourceProof.h_333d36903b4ea84f675d0573
  | apply Prove2MeSourceProof.h_333d36903b4ea84f675d0573 <;> assumption
