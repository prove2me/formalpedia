-- Prove2me | Theorems.hex_31.hex_1e.Thm_SoberonConvexBody_SphereGeometry_ae_all_coordinates_ne_zero
-- name    : SoberonConvexBody.SphereGeometry.ae_all_coordinates_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:54.555662+00:00
-- url     : https://prove2.me/theorems/311e093f-9381-4de3-b8e4-2defa82ea32f
-- title:
--   Sphere Geometry: ae all coordinates ne zero
-- statement:
--   Every coordinate is nonzero outside a set of sphere measure zero.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L142-L148
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L142-L148

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.ae_all_coordinates_ne_zero :
    ∀ᵐ (u : UnitSphere) ∂ sphereVolume, forall i : Fin 4, (u : V) i ≠ 0 := by sorry
