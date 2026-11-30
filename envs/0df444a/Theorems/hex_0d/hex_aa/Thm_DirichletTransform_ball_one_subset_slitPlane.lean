-- Prove2me | Theorems.hex_0d.hex_aa.Thm_DirichletTransform_ball_one_subset_slitPlane
-- name    : DirichletTransform.ball_one_subset_slitPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:14:06.636973+00:00
-- url     : https://prove2.me/theorems/0daadef7-5208-5d6b-96fb-fc7c9227047b
-- title:
--   Dirichlet Transform: ball one subset slit Plane
-- statement:
--   The unit disk about one avoids the principal logarithm's branch cut.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean#L46-L54
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean#L46-L54

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_10.hex_89.Def_Carlson_L_Series
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.ball_one_subset_slitPlane : Metric.ball (1 : ℂ) 1 ⊆ slitPlane := by sorry
