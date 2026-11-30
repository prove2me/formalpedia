-- Prove2me | Theorems.hex_19.hex_f4.Thm_ContinuousAt_jump_eq_zero
-- name    : ContinuousAt.jump_eq_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T01:57:20.354197+00:00
-- url     : https://prove2.me/theorems/19f48a5a-16dc-41f1-b531-e02eb60fdacd
-- title:
--   Continuous At: jump eq zero
-- statement:
--   The source theorem `ContinuousAt.jump_eq_zero` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L158-L159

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

theorem ContinuousAt.jump_eq_zero [T2Space E] (h' : 𝓝[<] t ≠ ⊥) (h : ContinuousAt f t) : Δ f t = 0 := by sorry
