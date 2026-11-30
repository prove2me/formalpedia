-- Prove2me | Theorems.hex_10.hex_17.Thm_SoberonConvexBody_SphereGeometry_closedSign_mul_self
-- name    : SoberonConvexBody.SphereGeometry.closedSign_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:08:32.972369+00:00
-- url     : https://prove2.me/theorems/10179b38-7473-4e18-a81d-b02b94a2d0d6
-- title:
--   Sphere Geometry: closed Sign mul self
-- statement:
--   The Sphere Geometry construction uses the closed Sign mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L40-L43
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L40-L43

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

theorem SoberonConvexBody.SphereGeometry.closedSign_mul_self (x : Real) : closedSign x * x = abs x := by sorry
