-- Prove2me | Theorems.hex_18.hex_a4.Thm_IsCadlag_leftJumpSet_eq_discontinuitySet
-- name    : IsCadlag.leftJumpSet_eq_discontinuitySet
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:21:07.484052+00:00
-- url     : https://prove2.me/theorems/18a405d1-3bd5-5562-85df-57431308a5cd
-- title:
--   Is Cadlag: left Jump Set eq discontinuity Set
-- statement:
--   For a càdlàg function, the left jump times are exactly its discontinuity points.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Cadlag.lean#L41-L48

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # cadlag functions

-/


open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

variable {ι E : Type*} [TopologicalSpace ι]

theorem IsCadlag.leftJumpSet_eq_discontinuitySet [LinearOrder ι] [OrderTopology ι]
    [TopologicalSpace E] [T2Space E] {f : ι → E} (hf : IsCadlag f) :
    leftJumpSet f = {t | ¬ ContinuousAt f t} := by sorry
