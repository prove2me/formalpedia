-- Prove2me | Theorems.hex_21.hex_55.Thm_CollectiveTreeExploration_Async_Optimality_acte_to_traversal
-- name    : CollectiveTreeExploration.Async.Optimality.acte_to_traversal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:47.981773+00:00
-- url     : https://prove2.me/theorems/21557b61-f4b2-5bf5-9034-c1be24078871
-- title:
--   ACTE with normalized regret $r$ yields fractional tree traversal with $(4/k,3r)$ overhead
-- statement:
--   Let $k\ge 1$ and let $\mathcal A$ be a legal deterministic asynchronous collective tree exploration (ACTE) algorithm for $k$ agents. Suppose that for some real $r\ge 0$, for every finite rooted tree $T$ with $n$ nodes and depth $D$ and every activation sequence $\sigma$, the number of moves $M(\mathcal A,T,\sigma)$ needed to visit all nodes satisfies
--   $$M(\mathcal A,T,\sigma)\le 2n+r\,k\,D,$$
--   i.e. $\mathcal A$ has normalized regret at most $r$. Then there is a deterministic fractional tree traversal algorithm $x(\cdot)$, defined on every well-formed traversal instance, with $(4/k,\,3r)$ overhead: on every instance whose underlying tree has $\mathcal L$ nodes and depth $D$,
--   $$\mathrm{Cost}(x(\cdot))\le \frac{4}{k}\,\mathcal L+3r\,D .$$
--
--   This is the normalized-regret form of the reduction from tree traversal to ACTE (a team of $k$ robots, each carrying mass $1/k$, explores the tree underlying the traversal instance and is stopped upon reaching the next layer). It is the first step of the $\Omega(\log^2 k)$ lower bound for ACTE.
--
--   **Formalization Note** Exploration objects are those of `Def_CollectiveTreeExploration_Async_Exploration` (agents learn the number of children of a vertex upon arrival), traversal objects those of `Def_CollectiveTreeExploration_Async_LB_Traversal`. The constants $4/k$ and $3r$ (instead of $c(k)/k$ and $c(k)$ in the source) account for a subdivision of each tree node into two vertices, which prevents the robots from learning the number of children of a layer node before the traversal instance reveals it.
-- source:
--   Cosson–Massoulié, 'Asynchronous Collective Tree Exploration: Communication Meets Randomness' (2025), §5.1 Lemma 5.2 and its proof in Appendix B.2 (pp. 9 and 18), adapted to the normalized-regret guarantee 2n + rkD of eq. (1).

import Mathlib
import Definitions.hex_6a.hex_9d.Def_CollectiveTreeExploration_Async_Exploration
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal

namespace CollectiveTreeExploration.Async.Optimality

open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async

/-- CM25 Lemma 5.2 (normalized-regret version): a legal `k`-agent ACTE algorithm exploring every
tree within `2n + r k D` moves yields a fractional tree traversal algorithm with
`(4/k, 3r)` overhead. -/
theorem acte_to_traversal (k : ℕ) (hk : 1 ≤ k) (A : ExplorationAlgorithm k)
    (hA : LegalExploration A) (r : ℝ) (hr : 0 ≤ r)
    (hbound : ∀ (T : ExpTree) (σ : ℕ → Fin k),
      ((movesToExplore A T σ : ℕ∞) : ℝ≥0∞) ≤
        2 * (T.size : ℝ≥0∞) + ENNReal.ofReal r * (k : ℝ≥0∞) * (T.depth : ℝ≥0∞)) :
    ∃ x : LB.FracAlg, LB.Feasible x ∧ LB.HasOverhead (4 / (k : ℝ)) (3 * r) x := by sorry

end CollectiveTreeExploration.Async.Optimality
