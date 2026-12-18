-- Prove2me | Theorems.hex_2e.hex_a1.Thm_BorsukRetracts_hasFixedPointProperty_of_rDominates
-- name    : BorsukRetracts.hasFixedPointProperty_of_rDominates
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:57:44.612826+00:00
-- url     : https://prove2.me/theorems/2ea1c1b0-85c9-5a1f-a22e-f7a54c114a3d
-- title:
--   $r$-domination preserves the fixed-point property
-- statement:
--   If $X$ $r$-dominates $Y$ ($X \ge_r Y$) and $X$ has the fixed-point property, then $Y$ has the fixed-point property.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter I.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension

namespace BorsukRetracts
theorem hasFixedPointProperty_of_rDominates {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : RDominates X Y) (hX : HasFixedPointProperty X) : HasFixedPointProperty Y := by
  sorry
end BorsukRetracts
