-- Prove2me | Theorems.hex_34.hex_04.Thm_SoberonConvexBody_SphereGeometry_absCoordinateProduct_nonneg
-- name    : SoberonConvexBody.SphereGeometry.absCoordinateProduct_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:44.112858+00:00
-- url     : https://prove2.me/theorems/340443f5-95ac-5977-b54b-3d73719229c0
-- title:
--   Sphere Geometry: abs Coordinate Product nonneg
-- statement:
--   The Sphere Geometry construction uses the abs Coordinate Product nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L154-L156
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean#L154-L156

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators

theorem SoberonConvexBody.SphereGeometry.absCoordinateProduct_nonneg (I : Finset (Fin 4)) (u : UnitSphere) :
    0 <= absCoordinateProduct I u := by sorry
