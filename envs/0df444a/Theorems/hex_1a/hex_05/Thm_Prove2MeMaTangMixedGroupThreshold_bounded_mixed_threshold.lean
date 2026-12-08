-- Prove2me | Theorems.hex_1a.hex_05.Thm_Prove2MeMaTangMixedGroupThreshold_bounded_mixed_threshold
-- name    : Prove2MeMaTangMixedGroupThreshold.bounded_mixed_threshold
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:09.489672+00:00
-- url     : https://prove2.me/theorems/1a0567db-efe5-531d-83a9-8a692d9d2478
-- title:
--   A bounded additive error on the specified mixed groups
-- statement:
--   There exist C>0 and d₀ such that for all d≥d₀, the least sample size whose coverage success fraction is at least one half on (Z/2Z)^d × Z/3Z differs from log₂N+log₂ log N by at most C. [Original source](https://arxiv.org/html/2602.05768v2#S4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ma-tang-random-subset-sums/BOUNDED-REMAINDER.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ma-tang-random-subset-sums/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ma-tang-random-subset-sums/FORMALIZATION.md)
-- source:
--   Ma and Tang, Problem 4.1, mixed-group bounded-error refinement, https://arxiv.org/html/2602.05768v2#S4

import Definitions.hex_74.hex_8a.Def_Prove2MeMaTangMixedGroupThreshold

open Prove2MeMaTangMixedGroupThreshold

open scoped BigOperators

theorem Prove2MeMaTangMixedGroupThreshold.bounded_mixed_threshold :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      let N := 3*2^d
      |(threshold (Mixed d) : ℝ)-(log2 N+log2 (Real.log N))| ≤ C := by sorry
