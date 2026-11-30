-- Prove2me | Theorems.hex_3a.hex_51.Thm_NRR_Geometry_ConvexBody_cutAreaLower_mono
-- name    : NRR.Geometry.ConvexBody.cutAreaLower_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:30:15.139947+00:00
-- url     : https://prove2.me/theorems/3a51359a-36de-5930-914f-4b9f6965f7e6
-- title:
--   Convex Body: cut Area Lower mono
-- statement:
--   The Convex Body construction uses the cut Area Lower mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L56-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L56-L64

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.cutAreaLower_mono
    (K : ConvexBody Plane) (u : Plane) {a b : ℝ} (hab : a ≤ b) :
    cutAreaLower K u a ≤ cutAreaLower K u b := by sorry
