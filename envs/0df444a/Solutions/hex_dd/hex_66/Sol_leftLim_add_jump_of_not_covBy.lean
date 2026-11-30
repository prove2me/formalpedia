-- Prove2me | solution 1 for leftLim_add_jump_of_not_covBy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:19:54.231432+00:00
-- url     : https://prove2.me/submissions/195c1f32-775f-41ad-aa08-7b4b116972d1

import Theorems.hex_34.hex_39.Thm_jump_of_not_covBy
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

theorem solution {E : Type*} [AddCommGroup E] [TopologicalSpace E] {f : T → E}
    (h : ∀ s, ¬ s ⋖ t) :
    leftLim f t + Δ f t = f t := by
  rw [jump_of_not_covBy h, add_sub_assoc', add_sub_cancel_left]
