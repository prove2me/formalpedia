-- Prove2me | Theorems.hex_0c.hex_55.Thm_continuousWithinAt_leftLimWithin_Iic_of_dense
-- name    : continuousWithinAt_leftLimWithin_Iic_of_dense
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:25:03.686633+00:00
-- url     : https://prove2.me/theorems/0c55e784-0857-4c5a-a8d1-60ef9a81e8aa
-- title:
--   continuous Within At left Lim Within Iic of dense
-- statement:
--   Dense version of `continuousWithinAt_leftLimWithin_Iic` with the stronger conclusion that the
--   regularisation is continuous along the *full* left neighbourhood `Iic a`. This needs `s` dense (so
--   that the within-neighbourhood is `NeBot` at the points which are not isolated on the left), the
--   single-point hypothesis `h` that `f` has a within left limit at `a`, and that `f` has a within
--   left limit at every point eventually to the left of `a`.
--
--   At a point `c` which is isolated on the left, `leftLimWithin f s c = f c`, hence we need those
--   points to belong to `s` (hypothesis `hs'`). If the order is densely ordered, there are no such
--   points to the left of `a`, except possibly a minimal element.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L265-L301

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

theorem continuousWithinAt_leftLimWithin_Iic_of_dense [TopologicalSpace α] [OrderTopology α]
    [T3Space β] {f : α → β} {s : Set α} {a : α} (hs : Dense s)
    (hs' : ∀ᶠ c in 𝓝[<] a, 𝓝[<] c = ⊥ → c ∈ s)
    (h : Tendsto f (𝓝[Iio a ∩ s] a) (𝓝 (leftLimWithin f s a)))
    (hlim : ∀ᶠ c in 𝓝[<] a, Tendsto f (𝓝[Iio c ∩ s] c) (𝓝 (leftLimWithin f s c))) :
    ContinuousWithinAt (leftLimWithin f s) (Iic a) a := by sorry
