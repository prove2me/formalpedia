-- Prove2me | Theorems.hex_2f.hex_9e.Thm_DynStrings_Supplement_sequentialGeometricRetry_extra_trials_tail
-- name    : DynStrings.Supplement.sequentialGeometricRetry_extra_trials_tail
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-09T18:22:36.540546+00:00
-- url     : https://prove2.me/theorems/2f9e0df5-b898-5713-a434-016d3f724d05
-- title:
--   Aggregate retries under conditional geometric bounds
-- statement:
--   Consider a finite sequence of calls on a probability space, each with a nonnegative integer retry count. Write $E$ for any event imposing prescribed lower bounds on the retry counts of the preceding calls. Suppose that adding the constraint that the next call retries at least $k$ times gives an event of probability at most $\Pr(E)p^k$. For $q$ calls and $4p\le1$, the probability that their total retry count reaches $q+2r$ is at most $p^r$.
-- source:
--   Supporting lemma for a Word-RAM refinement of Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Section 6, Theorem 6.1. This lemma bounds the cost of batched adaptive order-gap publications.

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Enum

open MeasureTheory
open scoped ENNReal

theorem DynStrings.Supplement.sequentialGeometricRetry_extra_trials_tail {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (retries : ℕ → Ω → ℕ) (calls extra : ℕ) (p : ℝ≥0∞)
    (small : 4 * p ≤ 1)
    (conditional : ∀ thresholds : List ℕ, thresholds.length < calls → ∀ k,
      let E : Set Ω := {ω | ∀ item ∈ thresholds.zipIdx, item.1 ≤ retries item.2 ω}
      μ (E ∩ {ω | k ≤ retries thresholds.length ω}) ≤ μ E * p ^ k) :
    μ {ω | calls + 2 * extra ≤ ∑ i ∈ Finset.range calls, retries i ω} ≤ p ^ extra := by sorry
