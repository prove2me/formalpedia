-- Prove2me | Theorems.hex_47.hex_18.Thm_mapClusterPt_rightLimWithin
-- name    : mapClusterPt_rightLimWithin
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:39:11.065788+00:00
-- url     : https://prove2.me/theorems/471882cf-2b1a-40c7-9464-5b7b0c68fd3f
-- title:
--   map Cluster Pt right Lim Within
-- statement:
--   The source theorem `mapClusterPt_rightLimWithin` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L192-L195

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

theorem mapClusterPt_rightLimWithin [TopologicalSpace α] [OrderTopology α]
    (f : α → β) {s : Set α} {a : α} (ha : a ∈ s) :
    MapClusterPt (rightLimWithin f s a) (𝓝[Ici a ∩ s] a) f := by sorry
