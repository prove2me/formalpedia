-- Prove2me | Theorems.hex_0b.hex_dc.Thm_SoberonConvexBody_linearRadialSet_subset_closedBall_three_halves
-- name    : SoberonConvexBody.linearRadialSet_subset_closedBall_three_halves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:22.907953+00:00
-- url     : https://prove2.me/theorems/0bdcc993-255e-5fae-8ca9-352304f2bba2
-- title:
--   Soberon Convex Body: linear Radial Set subset closed Ball three halves
-- statement:
--   The linear radial model lies in the ball of radius `3/2` under the same
--   smallness hypothesis.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L95-L116
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L95-L116

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.linearRadialSet_subset_closedBall_three_halves
    {tau eps M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 2) :
    linearRadialSet tau eps ⊆ Metric.closedBall (0 : E4) (3 / 2) := by sorry
