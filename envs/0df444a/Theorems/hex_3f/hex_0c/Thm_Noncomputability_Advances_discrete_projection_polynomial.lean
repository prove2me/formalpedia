-- Prove2me | Theorems.hex_3f.hex_0c.Thm_Noncomputability_Advances_discrete_projection_polynomial
-- name    : Noncomputability.Advances.discrete_projection_polynomial
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:13:08.628029+00:00
-- url     : https://prove2.me/theorems/3f0caa57-e9e2-5959-a688-c6ed224c2c20
-- title:
--   A discrete polynomial approximation with exact squared residual
-- statement:
--   Fix integers $0\le s<n$. Let $f$ be the indicator of zero on the grid $\{0,\ldots,n\}$. There exists a real polynomial $p$ of degree at most $s$ for which
--
--   $$
--   \sum_{i=0}^n(f(i)-p(i))^2=\prod_{a=0}^s\frac{n-a}{n+1+a}.
--   $$
--
--   This supplies a low-degree polynomial with explicit error for approximating a tensor-power projection.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, proof of Proposition 6, least-squares projection, lines 2002–2040.

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
open Polynomial

theorem Noncomputability.Advances.discrete_projection_polynomial (n s : ℕ) (hs : s < n) :
    ∃ p : ℝ[X], p.natDegree ≤ s ∧
      ∑ i ∈ Finset.range (n + 1), ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ)) ^ 2 =
        ∏ a ∈ Finset.range (s + 1), (((n : ℝ) - a) / (n + 1 + a)) := by sorry
