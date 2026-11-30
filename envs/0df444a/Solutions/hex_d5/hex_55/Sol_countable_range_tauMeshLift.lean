-- Prove2me | solution 1 for countable_range_tauMeshLift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:55:57.355191+00:00
-- url     : https://prove2.me/submissions/3e10966b-cc5a-48f7-86d9-fc31aafe2f39

import Definitions.hex_8f.hex_8f.Def_SourceProof_450c844688466746f1f15981
import Definitions.hex_ba.hex_00.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F010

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

section Estimate

section equation5

end equation5

end Estimate


theorem solution {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
    [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) (c : ℝ) :
    (Set.range (tauMeshLift S 𝓕 P n c)).Countable := by
  first
  | exact Prove2MeSourceProof.h_450c844688466746f1f15981
  | apply Prove2MeSourceProof.h_450c844688466746f1f15981 <;> assumption
