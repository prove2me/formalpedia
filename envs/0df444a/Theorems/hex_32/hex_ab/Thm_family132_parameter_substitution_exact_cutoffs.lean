-- Prove2me | Theorems.hex_32.hex_ab.Thm_family132_parameter_substitution_exact_cutoffs
-- name    : family132_parameter_substitution_exact_cutoffs
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T15:25:02.084566+00:00
-- url     : https://prove2.me/theorems/32abbf0c-4d0c-5b72-89df-c35bfcd7491a
-- title:
--   Exact parameter cutoffs for the explicit Family 132 tournament labeling
-- statement:
--   In the numeric parameter model from Counterexamples PR #58, let h(M) be Nat.log2(2M²) + 1, r(M) the least natural number whose square reaches M for M > 0, and t(M) = h(M) + 2. The bound t(M)² ≤ 4M holds exactly for M ≥ 57. For M ≥ 81, the label height satisfies h(M) ≤ r(M) exactly when M ≥ 290. Widening r to max(r, h) fits all labels and satisfies the square budget for M ≥ 57.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/87d9e87692b566e9ba609feacbdb516ffbb422f3/rows/132/substitution/lean

import Mathlib

theorem family132_parameter_substitution_exact_cutoffs :
    let h := fun M : ℕ => Nat.log2 (2 * M ^ 2) + 1
    let r := fun M : ℕ => Nat.sqrt (M - 1) + 1
    (∀ M : ℕ, (h M + 2) ^ 2 ≤ 4 * M ↔ 57 ≤ M) ∧
    (∀ M : ℕ, 81 ≤ M → (h M ≤ r M ↔ 290 ≤ M)) ∧
    (∀ M : ℕ, 0 < M → M ≤ r M ^ 2 ∧ ∀ z : ℕ, M ≤ z ^ 2 → r M ≤ z) ∧
    (∀ M : ℕ, 57 ≤ M → (max (r M) (h M)) ^ 2 ≤ 4 * M) := by sorry
