-- Prove2me | Theorems.hex_17.hex_fa.Thm_Noncomputability_Advances_discrete_projection_optimal
-- name    : Noncomputability.Advances.discrete_projection_optimal
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:13:19.885613+00:00
-- url     : https://prove2.me/theorems/17fa57af-061b-5cfd-b7fb-6a4b780a59e1
-- title:
--   The optimal least-squares fit to the endpoint of a finite grid
-- statement:
--   Fix integers $0\le s<n$. Let $f$ be the indicator of zero on the grid $\{0,\ldots,n\}$. Among real polynomials $p$ of degree at most $s$, the minimum squared error is attained and satisfies
--
--   $$
--   \min_{\deg p\le s}\sum_{i=0}^n(f(i)-p(i))^2
--   =\prod_{a=0}^s\frac{n-a}{n+1+a}>0.
--   $$
--
--   The identity determines the exact residual before taking its asymptotic exponential rate.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, proof of Proposition 6, least-squares projection, lines 2002–2040.

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
open Polynomial Finset

theorem Noncomputability.Advances.discrete_projection_optimal (n s : ℕ) (hs : s < n) :
    0 < ∏ a ∈ range (s+1), (((n : ℝ)-a)/(n+1+a)) ∧
    ∃ p : ℝ[X], p.natDegree ≤ s ∧
      (∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ))^2 =
        ∏ a ∈ range (s+1), (((n : ℝ)-a)/(n+1+a))) ∧
      ∀ q : ℝ[X], q.natDegree ≤ s →
        ∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ))^2 ≤
        ∑ i ∈ range (n+1), ((if i = 0 then 1 else 0 : ℝ) - q.eval (i : ℝ))^2 := by sorry
