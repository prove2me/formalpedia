-- Prove2me | Theorems.hex_1b.hex_89.Thm_KissingNumber_Pentagon_exclude_strong_cycle_with_eighteen
-- name    : KissingNumber.Pentagon.exclude_strong_cycle_with_eighteen
-- status  : Proved
-- author  : @studer
-- created : 2026-12-15T10:10:23.90234+00:00
-- url     : https://prove2.me/theorems/1b8989b8-fc3d-5f58-9f3b-0d9bbb2df56a
-- title:
--   A five-cycle obstruction to 18 additional projectively separated points in dimension five
-- statement:
--   Let $y_0,\ldots,y_4$ be unit vectors in $\mathbb R^5$ with $\langle y_i,y_{i+1}\rangle\le -0.788$ for every index modulo five. There are no 18 unit vectors $x_0,\ldots,x_{17}$ satisfying both
--   $$
--   |\langle x_j,x_k\rangle|\le 0.500004\quad (j\ne k),\qquad
--   |\langle y_i,x_j\rangle|\le 0.500004\quad (\text{all }i,j).
--   $$
--
--   In particular, a 41-point kissing configuration with 18 antipodal pairs cannot have its other five points arranged in such a cycle. The result does not require the cycle to be planar.
-- source:
--   Supporting theorem for the dimension-five kissing number problem https://prove2.me/theorems/d0c2e77c-119b-44ea-8bc9-e0d35d82b7a1. Uses the trace-free quartic method from https://prove2.me/theorems/1f01a899-2b6a-5900-a2a4-168688ebbcef and a five-cycle rounding argument.

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators

theorem KissingNumber.Pentagon.exclude_strong_cycle_with_eighteen (x : Fin 18 → Fin 5 → ℝ) (y : Fin 5 → Fin 5 → ℝ)
    (hx : ∀ j, (∑ k, x j k * x j k) = 1)
    (hy : ∀ i, (∑ k, y i k * y i k) = 1)
    (he : ∀ i, (∑ k, y i k * y (i+1) k) ≤ -0.788)
    (hh : ∀ i j, i ≠ j → |∑ k, x i k * x j k| ≤ 0.500004)
    (hm : ∀ j i, |∑ k, y i k * x j k| ≤ 0.500004) : False := by sorry
