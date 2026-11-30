-- Prove2me | Theorems.hex_19.hex_69.Thm_nhdsWithin_Iio_inter_neBot_of_exists_lt
-- name    : nhdsWithin_Iio_inter_neBot_of_exists_lt
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:50:45.592527+00:00
-- url     : https://prove2.me/theorems/19695fda-99a6-5d0f-9c5f-152780aafc10
-- title:
--   nhds Within Iio inter ne Bot of exists lt
-- statement:
--   The source theorem `nhdsWithin_Iio_inter_neBot_of_exists_lt` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L247-L254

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

theorem nhdsWithin_Iio_inter_neBot_of_exists_lt
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] {s : Set α} (hs : Dense s) {a : α}
    (ha : ∃ b, b < a) :
    (𝓝[Set.Iio a ∩ s] a).NeBot := by sorry
