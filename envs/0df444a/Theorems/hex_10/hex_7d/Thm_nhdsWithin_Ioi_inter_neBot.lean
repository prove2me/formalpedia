-- Prove2me | Theorems.hex_10.hex_7d.Thm_nhdsWithin_Ioi_inter_neBot
-- name    : nhdsWithin_Ioi_inter_neBot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:50:46.388606+00:00
-- url     : https://prove2.me/theorems/107def8c-5fb8-45db-9845-b83b1b414a97
-- title:
--   nhds Within Ioi inter ne Bot
-- statement:
--   If `s` is dense and `a` is not a maximum, then `a` is a right-accumulation point of `s`.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L81-L84

import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Regular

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

theorem nhdsWithin_Ioi_inter_neBot [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [NoMaxOrder α] {s : Set α} (hs : Dense s) (a : α) : (𝓝[Ioi a ∩ s] a).NeBot := by sorry
