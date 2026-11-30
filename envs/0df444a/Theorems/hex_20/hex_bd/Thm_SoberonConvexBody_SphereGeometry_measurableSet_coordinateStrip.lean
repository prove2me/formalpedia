-- Prove2me | Theorems.hex_20.hex_bd.Thm_SoberonConvexBody_SphereGeometry_measurableSet_coordinateStrip
-- name    : SoberonConvexBody.SphereGeometry.measurableSet_coordinateStrip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:03:31.415988+00:00
-- url     : https://prove2.me/theorems/20bde565-5670-42fc-8605-671c4ec8023d
-- title:
--   Sphere Geometry: measurable Set coordinate Strip
-- statement:
--   The Sphere Geometry construction uses the measurable Set coordinate Strip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L77-L79
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereBounds.lean#L77-L79

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.measurableSet_coordinateStrip (i : Fin 4) (h : Real) :
    MeasurableSet (coordinateStrip i h) := by sorry
