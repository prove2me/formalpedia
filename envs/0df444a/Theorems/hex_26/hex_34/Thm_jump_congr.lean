-- Prove2me | Theorems.hex_26.hex_34.Thm_jump_congr
-- name    : jump_congr
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:06.858652+00:00
-- url     : https://prove2.me/theorems/2634d08c-3111-4e33-9c45-13614551dd9b
-- title:
--   jump congr
-- statement:
--   The source theorem `jump_congr` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L104-L110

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

theorem jump_congr {E : Type*} [AddGroup E] [TopologicalSpace E] [T2Space E] {f g : T → E}
    (h : ∀ s ≤ t, f s = g s) :
    Δ f t = Δ g t := by sorry
