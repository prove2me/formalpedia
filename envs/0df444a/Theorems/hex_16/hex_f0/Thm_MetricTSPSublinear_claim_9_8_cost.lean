-- Prove2me | Theorems.hex_16.hex_f0.Thm_MetricTSPSublinear_claim_9_8_cost
-- name    : MetricTSPSublinear.claim_9_8_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:46:20.567054+00:00
-- url     : https://prove2.me/theorems/16f0e0bd-a17d-5b20-b4ca-d24599616228
-- title:
--   Claim 9.8 and peeling phase: query-cost bounds
-- statement:
--   The query-cost computations of the **peeling phase** and of **Claim 9.8** of Azarmehr–Behnezhad.
--
--   Peeling phase (p.39): "we make $\widetilde O(|U|/\Delta)$ attempts at sampling pivots … we can carry out this process using $\widetilde O(|U|/\Delta)\cdot\widetilde O(n^{1+5a_0})=\widetilde O(n^{5/3+6a_0})$ queries."
--
--   Claim 9.8: "Consider the conflict graph after removing $X$ and $X'$. Given a segment $e$, we can obtain the list of its neighbors in the conflict graph using $O(n^{4/3+6a_0})$ queries." Its proof ends with "We use $\widetilde O(n^{1+5a_0})$ per potential conflict, so the total cost is $(1+D(e))\cdot\widetilde O(n^{1+5a_0})=\widetilde O(n^{4/3+6a_0})$."
--
--   **Setting.**
--
--   1. $n\ge1$, and the current and initial fragment exponents satisfy $0\le a\le a_0$ (Lemma 5.1: $a$ starts at $a_0$ and only decreases).
--   2. The representation set $U=V\times[i_{\max}]$ has $|U|\le n^{1+a/10}$, since $i_{\max}=O(n^{a/10})$. The degree threshold satisfies $\Delta\ge n^{1/3}$.
--   3. The peeling phase makes $T\le K|U|/\Delta$ sampling attempts, for a constant $K\ge0$.
--   4. A non-discarded segment $e$ has $0\le D(e)\le K'n^{1/3+a/10}$ remaining potential conflicts, for a constant $K'\ge0$ (the discard threshold $\Delta|U|/(\varepsilon U^*)$).
--   5. Each call to Claim 9.7 (one attempt, or one potential conflict) costs $0\le c\le n^{1+5a_0}$ distance queries.
--
--   **Claim.**
--
--   1. The peeling phase uses at most
--   $$T\cdot c\le K\,n^{5/3+6a_0}$$
--   queries.
--   2. Building the adjacency list of $e$ uses at most
--   $$(1+D(e))\cdot c\le(1+K')\,n^{4/3+6a_0}$$
--   queries.
--
--   Polylogarithmic factors hidden by $\widetilde O$ are collected into the constants $K$ and $K'$. These bounds feed the $\widetilde O(n^{5/3+7a_0})$ query budget of Claims 9.6 and 9.10.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, Peeling Phase and Claim 9.8 with its proof (p.39)

import Mathlib

namespace MetricTSPSublinear

theorem claim_9_8_cost (n a a₀ U Δ T D c K K' : ℝ)
    (hn : 1 ≤ n) (ha : 0 ≤ a) (haa : a ≤ a₀)
    (hU : U ≤ n ^ (1 + a / 10)) (hΔ : n ^ ((1 : ℝ) / 3) ≤ Δ)
    (hT : T ≤ K * U / Δ) (hK : 0 ≤ K)
    (hD : 0 ≤ D ∧ D ≤ K' * n ^ ((1 : ℝ) / 3 + a / 10)) (hK' : 0 ≤ K')
    (hc : 0 ≤ c ∧ c ≤ n ^ (1 + 5 * a₀)) :
    T * c ≤ K * n ^ ((5 : ℝ) / 3 + 6 * a₀) ∧
    (1 + D) * c ≤ (1 + K') * n ^ ((4 : ℝ) / 3 + 6 * a₀) := by sorry

end MetricTSPSublinear
