-- Prove2me | solution 1 for martingaleSeqTop_eq_neg_predictableSeqTop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:06:55.321099+00:00
-- url     : https://prove2.me/submissions/a77dced2-3af2-4ffc-af0a-e633d93f73b5

import Definitions.hex_84.hex_3b.Def_SourceProof_97688d0ea4d83e87bc2578ab
import Definitions.hex_bb.hex_d2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F007
import Definitions.hex_ca.hex_f7.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F008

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


theorem solution {ι Ω E : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ι → Ω → E} (𝓕 : Filtration ι mΩ) (hstop : S ⊤ =ᶠ[ae P] 0)
    (n : ℕ) :
    martingaleSeqTop S 𝓕 P n =ᶠ[ae P] -predictableSeqTop S 𝓕 P n := by
  first
  | exact Prove2MeSourceProof.h_97688d0ea4d83e87bc2578ab
  | apply Prove2MeSourceProof.h_97688d0ea4d83e87bc2578ab <;> assumption
