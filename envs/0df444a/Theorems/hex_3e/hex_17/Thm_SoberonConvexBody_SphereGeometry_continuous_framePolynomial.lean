-- Prove2me | Theorems.hex_3e.hex_17.Thm_SoberonConvexBody_SphereGeometry_continuous_framePolynomial
-- name    : SoberonConvexBody.SphereGeometry.continuous_framePolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:08:15.395705+00:00
-- url     : https://prove2.me/theorems/3e17d64f-6b84-5f8f-b22f-857abafc7b1b
-- title:
--   Sphere Geometry: continuous frame Polynomial
-- statement:
--   The Sphere Geometry construction uses the continuous frame Polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L231-L235
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L231-L235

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

theorem SoberonConvexBody.SphereGeometry.continuous_framePolynomial (tau : Real) (q : Fin 4 -> V) :
    Continuous (framePolynomial tau q) := by sorry
