-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.frozen_terminal_cell_cash_telescope
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:08:37.032802+00:00
-- url     : https://prove2.me/submissions/cc18fb54-0172-4635-8793-d06b8477e08e

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic

open scoped BigOperators
set_option autoImplicit false

theorem solution (n : ℕ) (u : ℕ → ℝ) (endValue : ℝ)
    (drift loss cash : ℕ → ℝ)
    (hstep : ∀ i < n, u (i+1) + loss i = u i + drift i)
    (hCash : ∀ i < n, cash i ≤ loss i)
    (hEnd : endValue ≤ u n + drift n) :
    endValue + (∑ i ∈ Finset.range n, cash i) ≤
      u 0 + (∑ i ∈ Finset.range (n+1), drift i) := by
  have h1 : ∑ i ∈ Finset.range n, cash i ≤ ∑ i ∈ Finset.range n, (u i - u (i+1) + drift i) :=
    Finset.sum_le_sum fun i hi => by
      have := hstep i (Finset.mem_range.1 hi); have := hCash i (Finset.mem_range.1 hi); linarith
  have h2 : ∑ i ∈ Finset.range n, (u i - u (i+1) + drift i) = u 0 - u n + ∑ i ∈ Finset.range n, drift i := by
    rw [Finset.sum_add_distrib, Finset.sum_range_sub']
  rw [Finset.sum_range_succ]; linarith

