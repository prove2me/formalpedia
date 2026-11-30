-- Prove2me | Theorems.hex_0b.hex_5d.Thm_leftLimWithin_eq_of_isBot
-- name    : leftLimWithin_eq_of_isBot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:39:02.031543+00:00
-- url     : https://prove2.me/theorems/0b5d095d-81e2-4be7-9801-18f5dddd4fe6
-- title:
--   left Lim Within eq of is Bot
-- statement:
--   The source theorem `leftLimWithin_eq_of_isBot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L135-L141

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Left and right limits within a set
-/


open Set Filter

open Topology



variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

/-! ### The within-neighbourhood filter is `NeBot` under a density hypothesis -/

/-! ### Basic characterisations of the within left/right limit -/

theorem leftLimWithin_eq_of_isBot {f : α → β} {s : Set α} {a : α} (ha : IsBot a) :
    leftLimWithin f s a = f a := by sorry
