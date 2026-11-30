-- Prove2me | Theorems.hex_22.hex_19.Thm_jump_zero_u0027__p2m_81260a54610b
-- name    : jump_zero_u0027__p2m_81260a54610b
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:04.036004+00:00
-- url     : https://prove2.me/theorems/22195e5b-bdd1-5a27-ab0f-e6fb3f3c38b2
-- title:
--   jump zero
-- statement:
--   The source theorem `jump_zero'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L78-L79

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

@[simp]
theorem jump_zero_u0027__p2m_81260a54610b [T2Space E] : Δ (0 : T → E) t = 0 := by sorry
