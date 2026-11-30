-- Prove2me | Theorems.hex_38.hex_0e.Thm_SoberonConvexBody_BallReflection_integral_pos_of_open
-- name    : SoberonConvexBody.BallReflection.integral_pos_of_open
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:59.353125+00:00
-- url     : https://prove2.me/theorems/380e94fd-731b-5312-86cd-965debe139b4
-- title:
--   Ball Reflection: integral pos of open
-- statement:
--   A nonnegative integrand which is at least two on an explicit open set
--   has strictly positive integral over the ball.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L140-L159
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L140-L159

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.integral_pos_of_open (f : E4 -> Real) (hi : Integrable f ballMeasure)
    (h0 : forall x, 0 ≤ f x) (S : Set E4) (hS : IsOpen S) (hne : S.Nonempty)
    (hsub : S ⊆ Metric.closedBall (0 : E4) 1) (hfS : ∀ x ∈ S, 2 ≤ f x) :
    0 < ∫ x, f x ∂ballMeasure := by sorry
