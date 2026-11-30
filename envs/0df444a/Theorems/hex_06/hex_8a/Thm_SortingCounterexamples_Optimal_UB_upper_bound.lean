-- Prove2me | Theorems.hex_06.hex_8a.Thm_SortingCounterexamples_Optimal_UB_upper_bound
-- name    : SortingCounterexamples.Optimal.UB.upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:25.463139+00:00
-- url     : https://prove2.me/theorems/068aedc4-b297-496e-9309-4160c42e5c07
-- title:
--   Upper bound: one learner, $O(n\log n+nk)$ queries for every lie budget
-- statement:
--   There is an absolute constant $C>0$ and, for every $n$, a deterministic proper learner $A_n$ (not depending on the lie budget) such that for all $n\ge2$, $k\ge0$, every target ranking $\sigma$ and every oracle whose responses to $A_n$ contain at most $k$ untruthful counterexamples, the number $Q$ of queries up to and including the approved one satisfies
--   $$Q\ \le\ C\,(n\log n+nk).$$
--
--   This is the upper-bound half of Theorem 1.1, proved in Section 4.1 of the source with the log-concave weighted-majority learner (barycenter sorting with the hinge update (1)).
--
--   **Formalization Note** This is an auxiliary lemma of the mission's decomposition, stated in the mission's own definitions (`Def_SortingCounterexamples_Optimal_Protocol`, `Def_SortingCounterexamples_Optimal_WeightedUpdate`).
-- source:
--   N. Alon, S. Moran, S. Moran, Sorting from Counterexamples, STOC 2027 submission #549, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/549.pdf, Theorem 1.1 (upper bound), Section 4.1

import Mathlib
import Definitions.hex_96.hex_6b.Def_SortingCounterexamples_Optimal_Protocol

open MeasureTheory
open scoped ENNReal

namespace SortingCounterexamples.Optimal

/-- The upper-bound half of Theorem 1.1: one deterministic learner per `n`, independent of `k`,
is approved within `C (n log n + n k)` queries against every oracle that tells at most `k`
lies along the run. -/
theorem UB.upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ A : (n : ℕ) → DetLearner n, ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ,
      ∀ (σ : Ranking n) (O : Oracle n), RunAdmissible (A n) O σ k →
        ((queries (A n) O : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (C * rate n k) := by sorry

end SortingCounterexamples.Optimal
