-- Prove2me | Theorems.hex_40.hex_8a.Thm_leftLim_bot
-- name    : leftLim_bot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:38:59.947087+00:00
-- url     : https://prove2.me/theorems/408a0802-8523-4300-aff0-5ed14e2058ae
-- title:
--   left Lim bot
-- statement:
--   The source theorem `leftLim_bot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L42-L48

import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Order.LeftRightLim

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/


open Filter

open scoped Topology

variable {T E : Type*} [ConditionallyCompleteLinearOrder T] {f : T → E} {t : T}

open Function

@[simp]
theorem leftLim_bot {T E : Type*} [ConditionallyCompleteLinearOrderBot T] [TopologicalSpace E]
    (f : T → E) :
    leftLim f ⊥ = f ⊥ := by sorry
