-- Prove2me | Theorems.hex_42.hex_3d.Thm_SoberonConvexBody_SphereGeometry_integrable_continuous_sphere
-- name    : SoberonConvexBody.SphereGeometry.integrable_continuous_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:08:00.700555+00:00
-- url     : https://prove2.me/theorems/423dafdd-a2fa-5bcd-9e0c-3ec7550743b4
-- title:
--   Sphere Geometry: integrable continuous sphere
-- statement:
--   The Sphere Geometry construction uses the integrable continuous sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L82-L85
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L82-L85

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

theorem SoberonConvexBody.SphereGeometry.integrable_continuous_sphere {f : UnitSphere -> Real}
    (hf : Continuous f) : Integrable f sphereVolume := by sorry
