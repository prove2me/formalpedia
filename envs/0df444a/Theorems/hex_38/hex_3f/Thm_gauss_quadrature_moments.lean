-- Prove2me | Theorems.hex_38.hex_3f.Thm_gauss_quadrature_moments
-- name    : gauss_quadrature_moments
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T08:45:16.122404+00:00
-- url     : https://prove2.me/theorems/383f345c-1c05-53f8-a03f-daef45d0d611
-- title:
--   Finite nonnegative quadrature reproducing Gaussian even moments up to order 2k
-- statement:
--   For every $k$ there is a finite set of real nodes $a_s$ with nonnegative weights $w_s$ such that $\sum_s w_s a_s^{2m} = \mathbb{E}[g^{2m}] = (2m)!/(2^m m!)$ for all $m\le k$, where $g$ is a standard Gaussian (Gauss-Hermite quadrature with $k+1$ nodes).
-- source:
--   child lemma of Gram.reference

import Mathlib

theorem gauss_quadrature_moments (k : ℕ) :
    ∃ (S : Type) (_ : Fintype S) (w : S → ℝ) (a : S → ℝ), (∀ s, 0 ≤ w s) ∧
      ∀ m : ℕ, m ≤ k → ∑ s, w s * a s ^ (2 * m) = ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) * 2 ^ m) := by sorry
