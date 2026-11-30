-- Prove2me | solution 1 for leftLimWithin_leftLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:44:12.748039+00:00
-- url     : https://prove2.me/submissions/f2177a21-c4ee-432a-8ade-fc7d8a036047

import Theorems.hex_b2.hex_bc.Thm_ContinuousWithinAt_leftLimWithin_eq
import Theorems.hex_1c.hex_b7.Thm_continuousWithinAt_leftLimWithin_Iic
import Theorems.hex_79.hex_e1.Thm_continuousWithinAt_rightLimWithin_Ici_of_dense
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

/-! ### Regularisation: the within left/right limit is one-sided continuous within `s`

These mirror the original `continuousWithinAt_leftLim_Iic` etc.: they take only the single-point
hypothesis that `f` admits a within left (resp. right) limit at `a`, and split into cases according
to whether the within-neighbourhood at each nearby point is `⊥`, has no limit, or has a limit. The
conclusions are stated *within* `s` (`Iic a ∩ s` in place of `Iic a`); restricting to `s` is what
lets the degenerate cases go through, so no density hypothesis is needed. -/

theorem solution [TopologicalSpace α] [OrderTopology α] [T3Space β]
    {f : α → β} {s : Set α} {a : α}
    (h : Tendsto f (𝓝[Iio a ∩ s] a) (𝓝 (leftLimWithin f s a))) :
    leftLimWithin (leftLimWithin f s) s a = leftLimWithin f s a :=
  (continuousWithinAt_leftLimWithin_Iic h).leftLimWithin_eq
/-! ### Behaviour at infinity -/
