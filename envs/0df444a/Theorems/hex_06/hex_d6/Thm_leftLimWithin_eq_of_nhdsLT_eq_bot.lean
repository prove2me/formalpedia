-- Prove2me | Theorems.hex_06.hex_d6.Thm_leftLimWithin_eq_of_nhdsLT_eq_bot
-- name    : leftLimWithin_eq_of_nhdsLT_eq_bot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:38:59.385699+00:00
-- url     : https://prove2.me/theorems/06d69e37-8422-494d-accc-afbb57d121de
-- title:
--   left Lim Within eq of nhds LT eq bot
-- statement:
--   At a point which is isolated on the left, the within left limit is the value of the
--   function.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L112-L116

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

theorem leftLimWithin_eq_of_nhdsLT_eq_bot [TopologicalSpace α] [OrderTopology α] (f : α → β)
    (s : Set α) {a : α} (h : 𝓝[<] a = ⊥) : leftLimWithin f s a = f a := by sorry
