-- Prove2me | Theorems.hex_17.hex_3e.Thm_MetricTSPSublinear_claim_9_10
-- name    : MetricTSPSublinear.claim_9_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:41:56.871612+00:00
-- url     : https://prove2.me/theorems/173e2504-a273-5c55-a5e6-a9ea8c639b0f
-- title:
--   Claim 9.10: RGMM-phase estimate of the peeled matching size
-- statement:
--   **Claim 9.10** of Azarmehr–Behnezhad: "Conditioned on the peeling guarantees, we can compute an estimate $\widehat\mu_H$ satisfying $\frac{\mu(H)}{2}-\frac{\varepsilon U^*}{16}\le\widehat\mu_H\le\mu(H)$ with high probability, using $\widetilde O(n^{5/3+7a_0})$ distance queries."
--
--   This theorem is the quantitative content of the claim's proof, with the probabilistic and query-access parts made explicit as hypotheses.
--
--   **Setting.**
--
--   1. $H$ is the peeled conflict graph, viewed as a graph on the set $U$ of potential representations, with $|U|>0$ vertices. Its maximum matching size is $\mu_H$, its average degree $\bar d$ satisfies $0\le\bar d\le\Delta$, and $\Delta+1\le 2n^{1/3}$ by the peeling guarantee $\Delta=\widetilde O(n^{1/3})$.
--   2. $\varepsilon>0$ is the accuracy parameter, and $U^*>0$ is the upper bound on the number of segments. The parameters satisfy $|U|/(\varepsilon U^*)\le n^{a_0/10}$, where $n\ge1$ and $a_0\ge0$.
--   3. The matching-size estimator of Lemma 9.9 is run with $\varepsilon'=\varepsilon U^*/(16|U|)$. Its output $\widehat\mu$ satisfies the Lemma 9.9 guarantee $\frac{\mu_H}{2}-\varepsilon'|U|\le\widehat\mu\le\mu_H$.
--   4. The estimator makes $q\le K\,n^{1/3+a_0/5}$ adjacency-list computations, for some constant $K\ge0$. Each one costs $c\le n^{4/3+6a_0}$ distance queries (Claim 9.8).
--
--   **Claim.**
--
--   1. The estimate satisfies
--   $$\frac{\mu_H}{2}-\frac{\varepsilon U^*}{16}\le\widehat\mu\le\mu_H.$$
--   2. The Lemma 9.9 cost factor is bounded:
--   $$\frac{\bar d+1}{\varepsilon'^2}\le 512\,n^{1/3+a_0/5}.$$
--   3. The total number of distance queries is
--   $$q\cdot c\le K\,n^{5/3+7a_0}.$$
--
--   These are the three computations in the proof of Claim 9.10, with the polylogarithmic factors hidden by $\widetilde O$ collected into the constant $K$. They show that the RGMM phase fits in the $\widetilde O(n^{5/3+7a_0})$ query budget of Claim 9.6.
--
--   **Formalization Note** All quantities are real numbers; $|U|$ is written `U` and $U^*$ is `Ustar`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, Claim 9.10 and its proof (p.40)

import Mathlib

namespace MetricTSPSublinear

theorem claim_9_10 (n a₀ ε Ustar U Δ dbar μH μhat q c K : ℝ)
    (hn : 1 ≤ n) (ha₀ : 0 ≤ a₀) (hε : 0 < ε) (hUs : 0 < Ustar) (hU : 0 < U)
    (hest : μH / 2 - (ε * Ustar / (16 * U)) * U ≤ μhat ∧ μhat ≤ μH)
    (hd : 0 ≤ dbar ∧ dbar ≤ Δ) (hΔ : Δ + 1 ≤ 2 * n ^ ((1 : ℝ) / 3))
    (hratio : U / (ε * Ustar) ≤ n ^ (a₀ / 10))
    (hq : 0 ≤ q ∧ q ≤ K * n ^ ((1 : ℝ) / 3 + a₀ / 5))
    (hc : 0 ≤ c ∧ c ≤ n ^ ((4 : ℝ) / 3 + 6 * a₀)) (hK : 0 ≤ K) :
    (μH / 2 - ε * Ustar / 16 ≤ μhat ∧ μhat ≤ μH) ∧
    (dbar + 1) / (ε * Ustar / (16 * U)) ^ 2 ≤ 512 * n ^ ((1 : ℝ) / 3 + a₀ / 5) ∧
    q * c ≤ K * n ^ ((5 : ℝ) / 3 + 7 * a₀) := by sorry

end MetricTSPSublinear
