-- Prove2me | Theorems.hex_2d.hex_ea.Thm_MetricTSPSublinear_lemma_5_2_iterations
-- name    : MetricTSPSublinear.lemma_5_2_iterations
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:59:22.673923+00:00
-- url     : https://prove2.me/theorems/2dea9579-13eb-56f4-b4b8-19f20d05f78f
-- title:
--   Lemma 5.2: at most $1/\varepsilon$ refinement rounds and a constant final exponent
-- statement:
--   The iteration bound in the proof of **Lemma 5.2** of Azarmehr–Behnezhad: "Each iteration increases $K(S)$ by at least $\varepsilon\widehat M$. Since $K(S)\le K\le M\le\widehat M$, there are at most $1/\varepsilon$ iterations. Therefore, starting from $a=a_0$ and replacing $a$ by $a/10$ after each enlargement, the final value of $a$ is also a constant."
--
--   **Setting.**
--
--   1. $\varepsilon>0$, $\widehat M>0$, and $a_0>0$.
--   2. The terminal refinement performs $J$ enlargements. $K_0,K_1,\dots,K_J$ are the successive values of $K(S)$, with $K_0\ge0$ and $K_J\le\widehat M$ (Corollary 5.4: $K(S)\le K\le M\le\widehat M$).
--   3. Each enlargement increases $K(S)$ by at least $\varepsilon\widehat M$: $K_j+\varepsilon\widehat M\le K_{j+1}$ for $j<J$.
--   4. After $J$ enlargements the exponent is $a=a_0/10^J$.
--
--   **Claim.**
--
--   1. $J\le1/\varepsilon$.
--   2. The final exponent is bounded below by a positive constant independent of $n$:
--   $$0<\frac{a_0}{10^{1/\varepsilon}}\le a=\frac{a_0}{10^J}.$$
--
--   This justifies the treatment of $a$ as a positive constant throughout Sections 5–9, for example in $|S|=\widetilde O(n^{1-a})$ and the query bound $\widetilde O(n^{2-a/10})$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 5.2, proof of Lemma 5.2, first paragraph (p.17)

import Mathlib

namespace MetricTSPSublinear

theorem lemma_5_2_iterations (ε Mhat a₀ : ℝ) (hε : 0 < ε) (hM : 0 < Mhat) (ha₀ : 0 < a₀) (J : ℕ) (K : ℕ → ℝ)
    (h0 : 0 ≤ K 0) (hbound : K J ≤ Mhat) (hinc : ∀ j < J, K j + ε * Mhat ≤ K (j + 1)) :
    (J : ℝ) ≤ 1 / ε ∧ a₀ / (10 : ℝ) ^ (1 / ε) ≤ a₀ / (10 : ℝ) ^ J ∧ 0 < a₀ / (10 : ℝ) ^ J := by sorry

end MetricTSPSublinear
