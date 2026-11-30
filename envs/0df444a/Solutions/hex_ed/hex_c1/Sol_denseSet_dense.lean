-- Prove2me | solution 1 for denseSet_dense
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:38:36.82045+00:00
-- url     : https://prove2.me/submissions/9b81f832-8cd8-4613-a87e-e71f8e09a744

import Definitions.hex_e2.hex_27.Def_SourceProof_7cf6b1d19fd1f5d34044267e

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

theorem solution (ι : Type*) [Preorder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [SecondCountableTopology ι] : Dense (denseSet ι) := by
  first
  | exact Prove2MeSourceProof.h_7cf6b1d19fd1f5d34044267e
  | apply Prove2MeSourceProof.h_7cf6b1d19fd1f5d34044267e <;> assumption

