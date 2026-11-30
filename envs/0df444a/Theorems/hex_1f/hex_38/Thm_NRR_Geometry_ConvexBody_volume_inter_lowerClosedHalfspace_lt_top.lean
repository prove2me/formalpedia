-- Prove2me | Theorems.hex_1f.hex_38.Thm_NRR_Geometry_ConvexBody_volume_inter_lowerClosedHalfspace_lt_top
-- name    : NRR.Geometry.ConvexBody.volume_inter_lowerClosedHalfspace_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:35:45.056693+00:00
-- url     : https://prove2.me/theorems/1f388db0-e7a4-5ffc-a9b7-6df79d957e93
-- title:
--   Convex Body: volume inter lower Closed Halfspace lt top
-- statement:
--   The Convex Body construction uses the volume inter lower Closed Halfspace lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L32-L35
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L32-L35

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.volume_inter_lowerClosedHalfspace_lt_top
    (K : ConvexBody Plane) (u : Plane) (c : ℝ) :
    volume ((K : Set Plane) ∩ Geometry.lowerClosedHalfspace u c) < ⊤ := by sorry
