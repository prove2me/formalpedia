-- Prove2me | solution 1 for stronglyAdapted_predictableSeqStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:15:46.760407+00:00
-- url     : https://prove2.me/submissions/b095a21d-46fa-41df-a3de-dde1773cfad7

import Definitions.hex_5b.hex_bb.Def_SourceProof_0cf6568299584973c35702f2
import Definitions.hex_9c.hex_81.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F012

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

section UniformIntegrability

end UniformIntegrability

-- We define the step extensions of the discrete martingale and predictable parts.


theorem solution {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (S : ι → Ω → ℝ)
    (𝓕 : Filtration ι mΩ) (n : ℕ) :
    StronglyAdapted 𝓕 (predictableSeqStep P S 𝓕 n) := by
  first
  | exact Prove2MeSourceProof.h_0cf6568299584973c35702f2
  | apply Prove2MeSourceProof.h_0cf6568299584973c35702f2 <;> assumption
