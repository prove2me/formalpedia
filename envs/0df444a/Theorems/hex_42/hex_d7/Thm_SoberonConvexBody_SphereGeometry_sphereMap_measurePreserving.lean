-- Prove2me | Theorems.hex_42.hex_d7.Thm_SoberonConvexBody_SphereGeometry_sphereMap_measurePreserving
-- name    : SoberonConvexBody.SphereGeometry.sphereMap_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:44.048293+00:00
-- url     : https://prove2.me/theorems/42d72029-e2ac-54b2-9464-353f830ba284
-- title:
--   Sphere Geometry: sphere Map measure Preserving
-- statement:
--   Orthogonal changes of coordinates preserve the actual sphere measure.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L68-L88
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L68-L88

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.sphereMap_measurePreserving (e : V ≃ₗᵢ[Real] V) :
    MeasurePreserving (sphereMap e) sphereVolume sphereVolume := by sorry
