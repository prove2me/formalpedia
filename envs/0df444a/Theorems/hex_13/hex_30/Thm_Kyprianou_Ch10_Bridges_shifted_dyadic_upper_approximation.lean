-- Prove2me | Theorems.hex_13.hex_30.Thm_Kyprianou_Ch10_Bridges_shifted_dyadic_upper_approximation
-- name    : Kyprianou.Ch10.Bridges.shifted_dyadic_upper_approximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:06:08.824998+00:00
-- url     : https://prove2.me/theorems/133084da-590c-52e5-89ed-2da0bb18dccc
-- title:
--   Strictly upper dyadic observation times converge to the clock
-- statement:
--   Add one dyadic mesh width to ceiling approximations; this goes to zero without changing the direction of approximation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring

set_option autoImplicit false
open Filter
open scoped NNReal Topology

theorem Kyprianou.Ch10.Bridges.shifted_dyadic_upper_approximation (t : ℝ≥0) :
    (∀ n : ℕ, t ≤
      ((Nat.ceil (t * (2 : ℝ≥0)^n) : ℝ≥0) + 1) / (2 : ℝ≥0)^n) ∧
    Tendsto (fun n : ℕ =>
      ((Nat.ceil (t * (2 : ℝ≥0)^n) : ℝ≥0) + 1) / (2 : ℝ≥0)^n) atTop (nhds t) := by sorry
