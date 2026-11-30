-- Prove2me | Theorems.hex_12.hex_71.Thm_SoberonConvexBody_SphereGeometry_integral_centered_polynomial_high023
-- name    : SoberonConvexBody.SphereGeometry.integral_centered_polynomial_high023
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:12:44.768127+00:00
-- url     : https://prove2.me/theorems/127150ec-cc45-5290-84f3-e5d72b09c94b
-- title:
--   Sphere Geometry: integral centered polynomial high023
-- statement:
--   Exact rotated sphere integral for high character 023.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L106-L115
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L106-L115

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.SphereGeometry

theorem SoberonConvexBody.SphereGeometry.integral_centered_polynomial_high023
    (tau : Real) (q : Fin 4 -> V) (hq : Tensors.IsONFrame q) :
    (∫ u : UnitSphere,
      Cells.signCharacter ⟨ q, fun _ => 0 ⟩ {0,2,3} (u : V) *
        Tensors.tensorPolynomial tau (u : V) ∂ sphereVolume) =
      6 * coordinateMoment {0,2,3} * Tensors.A tau (q 0) (q 2) (q 3) := by sorry
