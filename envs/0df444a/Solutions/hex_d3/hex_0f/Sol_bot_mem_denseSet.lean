-- Prove2me | solution 1 for bot_mem_denseSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:29:59.631325+00:00
-- url     : https://prove2.me/submissions/a4f0e908-596a-4740-88c8-4a1e46bb6168

import Theorems.hex_ed.hex_c1.Thm_denseSet_dense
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
    [TopologicalSpace ι] [SecondCountableTopology ι] : ⊥ ∈ denseSet ι := by simp [denseSet]
