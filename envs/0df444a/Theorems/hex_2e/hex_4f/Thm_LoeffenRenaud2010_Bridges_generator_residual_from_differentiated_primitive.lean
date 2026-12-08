-- Prove2me | Theorems.hex_2e.hex_4f.Thm_LoeffenRenaud2010_Bridges_generator_residual_from_differentiated_primitive
-- name    : LoeffenRenaud2010.Bridges.generator_residual_from_differentiated_primitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:09:02.449192+00:00
-- url     : https://prove2.me/theorems/2e4feec0-223b-58a4-90fb-6f201772de59
-- title:
--   Differentiating a primitive generator residual gives scale harmonicity
-- statement:
--   Use a right derivative in the pure-jump case, and solve the primitive equation for the first derivative before differentiating in the Gaussian case.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.generator_residual_from_differentiated_primitive (I W JI JW : ℝ → ℝ) (σ c q x : ℝ)
    (hx : 0 < x)
    (hI : ∀ y > 0, HasDerivAt I (W y) y)
    (hW : DifferentiableAt ℝ W x)
    (hRes : ∀ y > 0, σ^2/2*deriv W y+c*W y+JI y-q*I y=1)
    (hJR : HasDerivWithinAt JI (JW x) (Ioi x) x)
    (hJ : σ ≠ 0 → HasDerivAt JI (JW x) x) :
    σ^2/2*iteratedDeriv 2 W x+c*deriv W x+JW x-q*W x=0 := by
  sorry
