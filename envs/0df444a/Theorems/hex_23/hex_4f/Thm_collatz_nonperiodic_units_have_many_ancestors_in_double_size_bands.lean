-- Prove2me | Theorems.hex_23.hex_4f.Thm_collatz_nonperiodic_units_have_many_ancestors_in_double_size_bands
-- name    : collatz_nonperiodic_units_have_many_ancestors_in_double_size_bands
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T20:03:43.046024+00:00
-- url     : https://prove2.me/theorems/234f97b4-687c-5bde-8277-1127f87f0dbb
-- title:
--   Uniform size-band lower bound for shortcut Collatz ancestors of nonperiodic units
-- statement:
--   For a positive nonperiodic shortcut Collatz start $y$ coprime to $3$ and every $X\ge y$, there are at least $(475/10000)(X/y)^{3/4}$ positive shortcut ancestors of $y$ in $(X,2X]$ that are coprime to $3$. The lower bound is uniform in $X$ and $y$.
-- source:
--   Inverse-tree weighting in the spirit of Ilia Krasikov and Jeffrey C. Lagarias, Bounds for the 3x+1 Problem using Difference Inequalities, https://arxiv.org/abs/math/0205002. The present Lean statement uses a uniform band and avoids eventual-asymptotic parameters.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate

theorem collatz_nonperiodic_units_have_many_ancestors_in_double_size_bands (y X : ℕ) (hy : 0 < y) (hyX : y ≤ X) (hunit : y%3≠0)
    (hnonperiodic : let step : ℕ → ℕ := fun x => if x%2=0 then x/2 else (3*x+1)/2
      ∀ t : ℕ, 0 < t → step^[t] y ≠ y) :
    let step : ℕ → ℕ := fun x => if x%2=0 then x/2 else (3*x+1)/2
    ∃ A : Finset ℕ,
      (∀ u ∈ A, X < u ∧ u ≤ 2*X ∧ u%3≠0 ∧ ∃ t : ℕ, step^[t] u=y) ∧
      (475:ℝ) * (X:ℝ)^(3/4:ℝ) ≤ 10000 * (A.card:ℝ) * (y:ℝ)^(3/4:ℝ) := by sorry
