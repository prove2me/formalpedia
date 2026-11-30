-- Prove2me | solution 1 for mem_denseSet_of_nhdsGT_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:10:33.489968+00:00
-- url     : https://prove2.me/submissions/841e9b59-dae1-455a-a457-446ff879a722

import Definitions.hex_e9.hex_27.Def_SourceProof_afa9895222c7ecbb824e4bf6
import Definitions.hex_20.hex_a2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F001

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology


theorem solution {ι : Type*} [Preorder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [SecondCountableTopology ι] {t : ι} (ht : 𝓝[>] t = ⊥) :
    t ∈ denseSet ι := by
  first
  | exact Prove2MeSourceProof.h_afa9895222c7ecbb824e4bf6
  | apply Prove2MeSourceProof.h_afa9895222c7ecbb824e4bf6 <;> assumption
