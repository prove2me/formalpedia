-- Prove2me | Theorems.hex_44.hex_7a.Thm_SoberonConvexBody_radialSet_symmDiff_linearRadialSet_le
-- name    : SoberonConvexBody.radialSet_symmDiff_linearRadialSet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:49.764715+00:00
-- url     : https://prove2.me/theorems/447af304-a98a-508b-9d28-299138029c90
-- title:
--   Soberon Convex Body: radial Set symm Diff linear Radial Set le
-- statement:
--   The exact radial body differs from the linear radial model by `O(eps^2)`
--   in four-dimensional volume.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L179-L190
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L179-L190

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.radialSet_symmDiff_linearRadialSet_le
    {tau eps M D : ℝ} (hM : 0 ≤ M) (hD0 : 0 ≤ D) (hDM : M^2 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 1)
    (hsmallD : D * eps^2 ≤ 1 / 4)
    (hdelta : 2 * D * eps^2 < 1) :
    volume.real (symmDiff (radialSet tau eps) (linearRadialSet tau eps)) ≤
      8 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by sorry
