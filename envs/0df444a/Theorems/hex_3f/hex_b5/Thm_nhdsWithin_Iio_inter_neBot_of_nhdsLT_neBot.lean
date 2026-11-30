-- Prove2me | Theorems.hex_3f.hex_b5.Thm_nhdsWithin_Iio_inter_neBot_of_nhdsLT_neBot
-- name    : nhdsWithin_Iio_inter_neBot_of_nhdsLT_neBot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:50:50.494917+00:00
-- url     : https://prove2.me/theorems/3fb5d29f-3005-4c87-943f-401e1011f0ec
-- title:
--   nhds Within Iio inter ne Bot of nhds LT ne Bot
-- statement:
--   If `s` is dense and `𝓝[<] a` is not bot, then `a` is a left-accumulation point of `s`.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L54-L63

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

theorem nhdsWithin_Iio_inter_neBot_of_nhdsLT_neBot [TopologicalSpace α] [OrderTopology α]
    {s : Set α} (hs : Dense s) (a : α) [(𝓝[<] a).NeBot] :
    (𝓝[Iio a ∩ s] a).NeBot := by sorry
