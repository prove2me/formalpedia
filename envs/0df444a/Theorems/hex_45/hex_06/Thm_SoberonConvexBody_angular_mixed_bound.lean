-- Prove2me | Theorems.hex_45.hex_06.Thm_SoberonConvexBody_angular_mixed_bound
-- name    : SoberonConvexBody.angular_mixed_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:04:05.573587+00:00
-- url     : https://prove2.me/theorems/4506efff-c29f-52a2-8394-512078b5730a
-- title:
--   Soberon Convex Body: angular mixed bound
-- statement:
--   A Lipschitz bound for `f` and a sup-norm bound for `f` control the mixed
--   quantity `f(v) - <u,v> f(u)`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffComparison.lean#L90-L115
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffComparison.lean#L90-L115

import Mathlib
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.angular_mixed_bound
    {tau L M : ℝ} (_hL : 0 ≤ L) (_hM : 0 ≤ M)
    (hlip : ∀ u v : E4, ‖u‖ = 1 → ‖v‖ = 1 →
      |angularPerturbation tau v - angularPerturbation tau u| ≤ L * ‖v - u‖)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    {u v : E4} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |angularPerturbation tau v -
        inner ℝ u v * angularPerturbation tau u| ≤
      L * ‖v - u‖ + M * (1 - inner ℝ u v) := by sorry
