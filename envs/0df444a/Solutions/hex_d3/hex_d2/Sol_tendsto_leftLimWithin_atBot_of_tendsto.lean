-- Prove2me | solution 1 for tendsto_leftLimWithin_atBot_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:40:43.10191+00:00
-- url     : https://prove2.me/submissions/28bd1276-bde2-4e53-a065-17641474c1a4

import Theorems.hex_3b.hex_31.Thm_tendsto_rightLimWithin_atBot_of_tendsto
import Theorems.hex_0f.hex_7d.Thm_tendsto_rightLimWithin_atTop_of_tendsto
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

/-! ### Behaviour at infinity -/

theorem solution [TopologicalSpace α] [OrderTopology α]
    [DenselyOrdered α] [NoMinOrder α] [T3Space β] {f : α → β} {s : Set α} {b : β} (hs : Dense s)
    (hlim : ∀ c, Tendsto f (𝓝[Iio c ∩ s] c) (𝓝 (leftLimWithin f s c)))
    (h : Tendsto f atBot (𝓝 b)) :
    Tendsto (leftLimWithin f s) atBot (𝓝 b) :=
  tendsto_rightLimWithin_atTop_of_tendsto (α := αᵒᵈ) hs hlim h
