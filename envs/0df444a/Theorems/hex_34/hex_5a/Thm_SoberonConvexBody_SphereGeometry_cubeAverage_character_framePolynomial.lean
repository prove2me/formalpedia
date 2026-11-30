-- Prove2me | Theorems.hex_34.hex_5a.Thm_SoberonConvexBody_SphereGeometry_cubeAverage_character_framePolynomial
-- name    : SoberonConvexBody.SphereGeometry.cubeAverage_character_framePolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:06:15.609132+00:00
-- url     : https://prove2.me/theorems/345a49d5-a085-557f-9877-064e244d6973
-- title:
--   Sphere Geometry: cube Average character frame Polynomial
-- statement:
--   Averaging the signed polynomial reduces to its weighted polynomial average.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L245-L257
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L245-L257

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

theorem SoberonConvexBody.SphereGeometry.cubeAverage_character_framePolynomial
    (tau : Real) (q : Fin 4 -> V) (I : Finset (Fin 4)) (u : UnitSphere)
    (hu : forall i : Fin 4, (u : V) i ≠ 0) :
    cubeAverage (fun v => coordinateCharacter I v * framePolynomial tau q v) u =
      coordinateCharacter I u * ((1 / 16 : Real) *
        ∑ s : SignQuad, cubeCharacter I s *
          framePolynomial tau q (sphereMap (signChange s) u)) := by sorry
