-- Prove2me | Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
-- name    : SoberonConvexBody.SphereGeometry.coordinateReflection_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:57.696814+00:00
-- url     : https://prove2.me/theorems/263cb491-6d11-5eb4-95c8-8ec759b124d0
-- title:
--   Sphere Geometry: coordinate Reflection apply
-- statement:
--   The Sphere Geometry construction uses the coordinate Reflection apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L261-L262
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L261-L262

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.coordinateReflection_apply (i j : Fin 4) (x : V) :
    coordinateReflection i x j = if j = i then -x j else x j := by sorry

attribute [defeq] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
