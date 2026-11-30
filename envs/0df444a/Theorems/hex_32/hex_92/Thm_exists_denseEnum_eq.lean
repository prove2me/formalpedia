-- Prove2me | Theorems.hex_32.hex_92.Thm_exists_denseEnum_eq
-- name    : exists_denseEnum_eq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:06.272585+00:00
-- url     : https://prove2.me/theorems/3292c2eb-2364-4ad1-adad-845319f28225
-- title:
--   exists dense Enum eq
-- statement:
--   The source theorem `exists_denseEnum_eq` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L146-L154

import Definitions.hex_7f.hex_a3.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F002

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

theorem exists_denseEnum_eq (ι : Type*) [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {d : ι}
    (hd : d ∈ denseSet ι) :
    ∃ k, denseEnum ι k = d := by sorry
