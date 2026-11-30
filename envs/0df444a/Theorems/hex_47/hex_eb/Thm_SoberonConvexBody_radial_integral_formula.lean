-- Prove2me | Theorems.hex_47.hex_eb.Thm_SoberonConvexBody_radial_integral_formula
-- name    : SoberonConvexBody.radial_integral_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:20.697128+00:00
-- url     : https://prove2.me/theorems/47eb157e-a9d7-5d1f-85e7-790c7e7263bf
-- title:
--   Soberon Convex Body: radial integral formula
-- statement:
--   The generalized polar-coordinate theorem from mathlib is the foundation
--   for the exact radial integral identity.  This lemma specializes it to dimension
--   four and to star-shaped radial sets.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L507-L610
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L507-L610

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.radial_integral_formula
    (tau eps : ℝ) (g : E4 → ℝ)
    (hg : Measurable g)
    (hangular : ∀ r : ℝ, 0 < r → ∀ u : E4, ‖u‖ = 1 → g (r • u) = g u)
    (hpos : ∀ u : E4, ‖u‖ = 1 → 0 ≤ 1 + eps * angularPerturbation tau u) :
    ∫ x in radialSet tau eps, g x =
      (1/4 : ℝ) * ∫ u : Metric.sphere (0 : E4) 1,
        g u * (1 + eps * angularPerturbation tau u) ∂(volume.toSphere) := by sorry
