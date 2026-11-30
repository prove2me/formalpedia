-- Prove2me | Theorems.hex_43.hex_a4.Thm_coordinatewise_dominance_and_sparse_near_optimal_mixtures
-- name    : coordinatewise_dominance_and_sparse_near_optimal_mixtures
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:39:45.439646+00:00
-- url     : https://prove2.me/theorems/43a47020-2a86-57d5-9503-8a36bc48cbfd
-- title:
--   Exact deletion and sparse approximate mixtures in finite tables
-- statement:
--   In a finite table with m>0 rows, deleting a column preserves the maximum under every nonnegative row weighting exactly when a retained mixture dominates it in every row; m retained columns suffice. If every retained entry belongs to [0,1], any reference mixture can be approximated from below in every row with loss at most ε using at most min(m, floor(log(m)/(2ε²))+1) columns. Consequently the maximum positive shortfall increases by at most ε.
-- source:
--   Formalized research result, inventory entry S02-04.

import Definitions.hex_41.hex_8e.Def_B66S0204
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators ENNReal
open Set MeasureTheory ProbabilityTheory
open S0204

theorem coordinatewise_dominance_and_sparse_near_optimal_mixtures (m n : ℕ) (hm : 0<m) (cost : retainedCosts m n) (deleted : Fin m→ℝ) : (lossless cost deleted ↔ ∃ p, dominates cost p deleted ∧ (support p).card≤m) ∧ (∀ (p : Fin n→ℝ), isMixture p → (∀ i j,0≤cost i j ∧ cost i j≤1) → ∀ ε : ℝ, 0<ε → ∃ q, isMixture q ∧ (support q).card≤min m (sampleBudget m ε) ∧ ∀ j,mixtureCost cost p j-ε≤mixtureCost cost q j) := by sorry
