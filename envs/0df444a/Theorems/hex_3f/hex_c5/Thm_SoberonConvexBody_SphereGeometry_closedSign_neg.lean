-- Prove2me | Theorems.hex_3f.hex_c5.Thm_SoberonConvexBody_SphereGeometry_closedSign_neg
-- name    : SoberonConvexBody.SphereGeometry.closedSign_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:06:34.925401+00:00
-- url     : https://prove2.me/theorems/3fc5b9fc-34a8-5382-80ea-acd5a7be8f6c
-- title:
--   Sphere Geometry: closed Sign neg
-- statement:
--   The Sphere Geometry construction uses the closed Sign neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L30-L38
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L30-L38

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.closedSign_neg (x : Real) (hx : x ≠ 0) :
    closedSign (-x) = -closedSign x := by sorry
