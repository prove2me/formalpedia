-- Prove2me | Theorems.hex_04.hex_5d.Thm_NRR_Geometry_ConvexBody_cutAreaLower_le_area
-- name    : NRR.Geometry.ConvexBody.cutAreaLower_le_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:45.243802+00:00
-- url     : https://prove2.me/theorems/045df353-cb65-5fca-8d9b-2a396626c829
-- title:
--   Convex Body: cut Area Lower le area
-- statement:
--   The Convex Body construction uses the cut Area Lower le area property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L78-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L78-L82

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.cutAreaLower_le_area
    (K : ConvexBody Plane) (u : Plane) (c : ℝ) :
    cutAreaLower K u c ≤ K.area := by sorry
