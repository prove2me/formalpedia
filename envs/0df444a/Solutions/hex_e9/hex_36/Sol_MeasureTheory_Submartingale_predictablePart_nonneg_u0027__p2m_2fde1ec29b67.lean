-- Prove2me | solution 1 for MeasureTheory.Submartingale.predictablePart_nonneg_u0027__p2m_2fde1ec29b67
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:06:09.714053+00:00
-- url     : https://prove2.me/submissions/05a27e6d-c5ff-4aab-8c7c-bfa9507c6450

import Definitions.hex_ad.hex_4d.Def_SourceProof_2fde1ec29b675e2a9b9846b7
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
    [LocallyFiniteOrder ι] [OrderBot ι] [SuccOrder ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E]
    [IsOrderedAddMonoid E] {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} (hs : Submartingale S 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ n, 0 ≤ _root_.predictablePart S 𝓕 P n ω := by
  first
  | exact Prove2MeSourceProof.h_2fde1ec29b675e2a9b9846b7
  | apply Prove2MeSourceProof.h_2fde1ec29b675e2a9b9846b7 <;> assumption
