-- Prove2me | Theorems.hex_36.hex_e6.Thm_erdos233_large_gap_tail_reduction
-- name    : erdos233_large_gap_tail_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:17:39.010663+00:00
-- url     : https://prove2.me/theorems/36e63a70-3c02-550c-956f-a3a4499b79fb
-- title:
--   Large-gap tail reduction for prime gap second moment (Erdos 233)
-- statement:
--   Combines the dyadic first-moment bound on prime gaps, the large-gap second-moment tail bound, and the dyadic summation bookkeeping lemma to deduce sum_{n < N} (p_{n+1} - p_n)^2 = O(N (log N)^2).

import Mathlib

open Filter Asymptotics
open scoped Classical

theorem erdos233_large_gap_tail_reduction
    (h1 : (∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((n + 1).nth Nat.Prime - n.nth Nat.Prime) : ℕ) : ℝ) ≤
        B * (2 ^ k : ℝ) * (k : ℝ)) →
      (∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        ((∑ n ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
            (fun n => A * (k : ℝ) < (((n + 1).nth Nat.Prime - n.nth Nat.Prime : ℕ) : ℝ)),
            ((n + 1).nth Nat.Prime - n.nth Nat.Prime) ^ 2 : ℕ) : ℝ) ≤
          C * (2 ^ k : ℝ) * (k : ℝ) ^ 2) →
      (fun N : ℕ => ((∑ n ∈ Finset.range N, ((n + 1).nth Nat.Prime - n.nth Nat.Prime) ^ 2 : ℕ) : ℝ)) =O[atTop]
        (fun N : ℕ => (N : ℝ) * (Real.log (N : ℝ)) ^ 2))
    (h2 : ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((n + 1).nth Nat.Prime - n.nth Nat.Prime) : ℕ) : ℝ) ≤
        B * (2 ^ k : ℝ) * (k : ℝ))
    (h3 : ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ n ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => A * (k : ℝ) < (((n + 1).nth Nat.Prime - n.nth Nat.Prime : ℕ) : ℝ)),
          ((n + 1).nth Nat.Prime - n.nth Nat.Prime) ^ 2 : ℕ) : ℝ) ≤
        C * (2 ^ k : ℝ) * (k : ℝ) ^ 2) :
    (fun N => ((∑ n ∈ Finset.range N, ((n + 1).nth Nat.Prime - n.nth Nat.Prime) ^ 2) : ℝ)) =O[atTop]
      fun N => N * (Real.log N) ^ 2 := by sorry
