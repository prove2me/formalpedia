-- Prove2me | Theorems.hex_36.hex_ca.Thm_SoberonConvexBody_shrunkenLinearRadialSet_subset_radialSet
-- name    : SoberonConvexBody.shrunkenLinearRadialSet_subset_radialSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:47.186567+00:00
-- url     : https://prove2.me/theorems/36cae170-cf34-59cc-a89d-4e7304336646
-- title:
--   Soberon Convex Body: shrunken Linear Radial Set subset radial Set
-- statement:
--   A quadratic uniform shrink of the linear radial model lies inside the exact
--   radial model.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L127-L175
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L127-L175

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.shrunkenLinearRadialSet_subset_radialSet
    {tau eps M D : ℝ} (_hM : 0 ≤ M)
    (hD : M^2 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 1)
    (hsmallD : D * eps^2 ≤ 1 / 4) :
    shrunkenLinearRadialSet tau eps D ⊆ radialSet tau eps := by sorry
