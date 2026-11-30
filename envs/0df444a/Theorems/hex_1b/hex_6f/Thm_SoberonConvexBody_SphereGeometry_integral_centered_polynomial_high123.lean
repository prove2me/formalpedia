-- Prove2me | Theorems.hex_1b.hex_6f.Thm_SoberonConvexBody_SphereGeometry_integral_centered_polynomial_high123
-- name    : SoberonConvexBody.SphereGeometry.integral_centered_polynomial_high123
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:13:18.768576+00:00
-- url     : https://prove2.me/theorems/1b6fb855-dab9-412a-81a9-7e898ca05528
-- title:
--   Sphere Geometry: integral centered polynomial high123
-- statement:
--   Exact rotated sphere integral for high character 123.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L94-L103
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L94-L103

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

theorem SoberonConvexBody.SphereGeometry.integral_centered_polynomial_high123
    (tau : Real) (q : Fin 4 -> V) (hq : Tensors.IsONFrame q) :
    (∫ u : UnitSphere,
      Cells.signCharacter ⟨ q, fun _ => 0 ⟩ {1,2,3} (u : V) *
        Tensors.tensorPolynomial tau (u : V) ∂ sphereVolume) =
      6 * coordinateMoment {1,2,3} * Tensors.A tau (q 1) (q 2) (q 3) := by sorry
