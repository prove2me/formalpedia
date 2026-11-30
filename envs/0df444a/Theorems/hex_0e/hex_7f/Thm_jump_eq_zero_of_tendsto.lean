-- Prove2me | Theorems.hex_0e.hex_7f.Thm_jump_eq_zero_of_tendsto
-- name    : jump_eq_zero_of_tendsto
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:03.918879+00:00
-- url     : https://prove2.me/theorems/0e7f2389-7b21-47f5-b898-0a2adf80a358
-- title:
--   jump eq zero of tendsto
-- statement:
--   The source theorem `jump_eq_zero_of_tendsto` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L147-L150

import Definitions.hex_52.hex_d7.Def_BrownianMotion_StochasticIntegral_Jump_F000

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/


open Filter

open scoped Topology

variable {T E : Type*} [ConditionallyCompleteLinearOrder T] {f : T → E} {t : T}

open Function

variable [TopologicalSpace T] [OrderTopology T] [AddGroup E] [TopologicalSpace E]

theorem jump_eq_zero_of_tendsto [T2Space E] (h : 𝓝[<] t ≠ ⊥) (h' : Tendsto f (𝓝[<] t) (𝓝 (f t))) :
    Δ f t = 0 := by sorry
