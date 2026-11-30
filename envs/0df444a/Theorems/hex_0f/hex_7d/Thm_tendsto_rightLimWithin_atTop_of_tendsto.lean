-- Prove2me | Theorems.hex_0f.hex_7d.Thm_tendsto_rightLimWithin_atTop_of_tendsto
-- name    : tendsto_rightLimWithin_atTop_of_tendsto
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:07:38.606033+00:00
-- url     : https://prove2.me/theorems/0f7d9738-95a6-531f-be5c-0e3df6a0543e
-- title:
--   tendsto right Lim Within at Top of tendsto
-- statement:
--   The source theorem `tendsto_rightLimWithin_atTop_of_tendsto` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L370-L382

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

theorem tendsto_rightLimWithin_atTop_of_tendsto [TopologicalSpace α] [OrderTopology α]
    [DenselyOrdered α] [NoMaxOrder α] [T3Space β] {f : α → β} {s : Set α} {b : β} (hs : Dense s)
    (hlim : ∀ c, Tendsto f (𝓝[Ioi c ∩ s] c) (𝓝 (rightLimWithin f s c)))
    (h : Tendsto f atTop (𝓝 b)) :
    Tendsto (rightLimWithin f s) atTop (𝓝 b) := by sorry
