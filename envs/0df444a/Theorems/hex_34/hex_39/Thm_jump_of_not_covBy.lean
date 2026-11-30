-- Prove2me | Theorems.hex_34.hex_39.Thm_jump_of_not_covBy
-- name    : jump_of_not_covBy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:09.224768+00:00
-- url     : https://prove2.me/theorems/34396028-fdd8-5b87-9698-a7bc4f3ab375
-- title:
--   jump of not cov By
-- statement:
--   The source theorem `jump_of_not_covBy` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L50-L52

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

theorem jump_of_not_covBy [AddGroup E] [TopologicalSpace E] (h : ∀ s, ¬ s ⋖ t) :
    Δ f t = f t - Function.leftLim f t := by sorry
