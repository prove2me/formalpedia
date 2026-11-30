-- Prove2me | Theorems.hex_29.hex_ea.Thm_SoberonConvexBody_SphereGeometry_sum_cubeCharacter_nonempty
-- name    : SoberonConvexBody.SphereGeometry.sum_cubeCharacter_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:08:14.343801+00:00
-- url     : https://prove2.me/theorems/29ea084d-7b0f-5b80-ac84-1a7bdb1f8252
-- title:
--   Sphere Geometry: sum cube Character nonempty
-- statement:
--   The Sphere Geometry construction uses the sum cube Character nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L152-L157
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L152-L157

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

theorem SoberonConvexBody.SphereGeometry.sum_cubeCharacter_nonempty (I : Finset (Fin 4)) (hI : I.Nonempty) :
    (∑ s : SignQuad, cubeCharacter I s) = 0 := by sorry
