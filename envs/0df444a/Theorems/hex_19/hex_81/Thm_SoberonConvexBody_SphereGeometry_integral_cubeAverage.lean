-- Prove2me | Theorems.hex_19.hex_81.Thm_SoberonConvexBody_SphereGeometry_integral_cubeAverage
-- name    : SoberonConvexBody.SphereGeometry.integral_cubeAverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:05:38.809714+00:00
-- url     : https://prove2.me/theorems/1981d542-c750-5ea2-af5f-174419a42373
-- title:
--   Sphere Geometry: integral cube Average
-- statement:
--   The Sphere Geometry construction uses the integral cube Average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L179-L189
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L179-L189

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

theorem SoberonConvexBody.SphereGeometry.integral_cubeAverage (f : UnitSphere -> Real)
    (hf : Integrable f sphereVolume) :
    (∫ u, cubeAverage f u ∂ sphereVolume) =
      ∫ u, f u ∂ sphereVolume := by sorry
