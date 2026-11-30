-- Prove2me | Theorems.hex_18.hex_cc.Thm_SoberonConvexBody_highWalsh_supportBody_radialSet_quadratic
-- name    : SoberonConvexBody.highWalsh_supportBody_radialSet_quadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:32.315134+00:00
-- url     : https://prove2.me/theorems/18cc809d-38cd-40b8-bc7d-a52eec228fc8
-- title:
--   Soberon Convex Body: high Walsh support Body radial Set quadratic
-- statement:
--   Uniform vector version for the five high Walsh coefficients.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L485-L513
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialComparison.lean#L485-L513

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.highWalsh_supportBody_radialSet_quadratic (tau : ℝ) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps, |eps| < eps0 → ∀ c,
        ‖highWalsh (supportMeasure tau eps) c -
          highWalsh (radialMeasure tau eps) c‖ ≤ C * eps^2 := by sorry
