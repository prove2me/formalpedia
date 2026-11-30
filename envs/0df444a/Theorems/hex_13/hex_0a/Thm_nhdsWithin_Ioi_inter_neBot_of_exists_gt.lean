-- Prove2me | Theorems.hex_13.hex_0a.Thm_nhdsWithin_Ioi_inter_neBot_of_exists_gt
-- name    : nhdsWithin_Ioi_inter_neBot_of_exists_gt
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:50:48.606123+00:00
-- url     : https://prove2.me/theorems/130a0912-d208-4dc0-8d2f-e349e0baa11b
-- title:
--   nhds Within Ioi inter ne Bot of exists gt
-- statement:
--   The source theorem `nhdsWithin_Ioi_inter_neBot_of_exists_gt` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L256-L263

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

/-! ### Basic characterisations of the within left/right limit -/

/-! ### Regularisation: the within left/right limit is one-sided continuous within `s`

These mirror the original `continuousWithinAt_leftLim_Iic` etc.: they take only the single-point
hypothesis that `f` admits a within left (resp. right) limit at `a`, and split into cases according
to whether the within-neighbourhood at each nearby point is `⊥`, has no limit, or has a limit. The
conclusions are stated *within* `s` (`Iic a ∩ s` in place of `Iic a`); restricting to `s` is what
lets the degenerate cases go through, so no density hypothesis is needed. -/

theorem nhdsWithin_Ioi_inter_neBot_of_exists_gt
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] {s : Set α} (hs : Dense s) {a : α}
    (ha : ∃ b, a < b) :
    (𝓝[Set.Ioi a ∩ s] a).NeBot := by sorry
