-- Prove2me | Theorems.hex_29.hex_ac.Thm_SoberonConvexBody_SphereGeometry_integral_eq_zero_of_odd_symmetry
-- name    : SoberonConvexBody.SphereGeometry.integral_eq_zero_of_odd_symmetry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:29.43919+00:00
-- url     : https://prove2.me/theorems/29aca856-6c83-50d5-9f3c-cebad88de7eb
-- title:
--   Sphere Geometry: integral eq zero of odd symmetry
-- statement:
--   Sphere integration annihilates functions odd under an orthogonal
--   symmetry. No integrability assumption is needed for the totalized integral.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L213-L220
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L213-L220

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.integral_eq_zero_of_odd_symmetry
    (e : V ≃ₗᵢ[Real] V) (f : UnitSphere -> Real)
    (h : forall u, f (sphereMap e u) = -f u) :
    (∫ u, f u ∂ sphereVolume) = 0 := by sorry
