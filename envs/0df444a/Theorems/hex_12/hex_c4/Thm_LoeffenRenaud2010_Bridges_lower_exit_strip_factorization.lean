-- Prove2me | Theorems.hex_12.hex_c4.Thm_LoeffenRenaud2010_Bridges_lower_exit_strip_factorization
-- name    : LoeffenRenaud2010.Bridges.lower_exit_strip_factorization
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:53:33.161915+00:00
-- url     : https://prove2.me/theorems/12c4a28c-560e-5af9-8bd3-b74116208c10
-- title:
--   Factor the exponential from the lower-exit scale integral
-- statement:
--   Move the constant exponential across the interval integral to express the formula in the derivative-ready form.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.lower_exit_strip_factorization (ψ W : ℝ → ℝ) (q φ θ x : ℝ) :
    Real.exp (θ*x) * (1 + (q-ψ θ) * ∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y) -
      (q-ψ θ)/(φ-θ)*W x =
    Real.exp (θ*x) + (q-ψ θ) * (∫ y in (0 : ℝ)..x, Real.exp (θ*(x-y))*W y) -
      (q-ψ θ)/(φ-θ)*W x := by
  sorry
