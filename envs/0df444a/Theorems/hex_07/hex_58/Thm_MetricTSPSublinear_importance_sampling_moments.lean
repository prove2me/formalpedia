-- Prove2me | Theorems.hex_07.hex_58.Thm_MetricTSPSublinear_importance_sampling_moments
-- name    : MetricTSPSublinear.importance_sampling_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:40:53.865705+00:00
-- url     : https://prove2.me/theorems/07585a02-8c24-5c68-ac30-3624ef545642
-- title:
--   Lemma 3.4: importance-sampling estimator is unbiased, range $[0,B]$, second moment $\le BX$
-- statement:
--   The moment facts behind **Lemma 3.4 (Importance Sampling)** of Azarmehr–Behnezhad: "Sample $s$ indices $I_1,\dots,I_s$ independently, with $\Pr[I_j=i]=p_i=b_i/B$, and define the unbiased estimator $\widehat X=\frac1s\sum_{j=1}^s\frac{x_{I_j}}{p_{I_j}}$." The lemma then applies Bernstein's inequality, which needs a range bound and a variance bound for a single sample.
--
--   **Setting.**
--
--   1. $x_1,\dots,x_N\ge0$ and bounds $b_i>0$ satisfy $x_i\le b_i$.
--   2. $B=\sum_ib_i$, $X=\sum_ix_i$, and $p_i=b_i/B$.
--   3. $s\ge1$ is the number of samples.
--
--   **Claim.**
--
--   1. (Range) $0\le x_i/p_i\le B$ for every $i$.
--   2. (Mean) $\sum_ip_i\,(x_i/p_i)=X$.
--   3. (Second moment) $\sum_ip_i\,(x_i/p_i)^2\le B\,X$.
--   4. (Unbiasedness) Averaging over independent indices $I\in[N]^s$ with $\Pr[I]=\prod_jp_{I_j}$,
--   $$\sum_{I\in[N]^s}\Bigl(\prod_{j=1}^sp_{I_j}\Bigr)\cdot\frac1s\sum_{j=1}^s\frac{x_{I_j}}{p_{I_j}}=X .$$
--
--   Items 1–3 are exactly the inputs to Bernstein's inequality: one sample lies in $[0,B]$ and has variance at most $BX\le BU$. They give the sample size $s=O\bigl(\tfrac{B}{\varepsilon^2U}\log\tfrac1\delta\bigr)$ of Lemma 3.4. Item 4 is the stated unbiasedness.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 3, Lemma 3.4 (Importance Sampling), 'define the unbiased estimator' and the Bernstein ingredients (p.11)

import Mathlib

namespace MetricTSPSublinear

theorem importance_sampling_moments (N s : ℕ) (hs : 0 < s) (x b : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxb : ∀ i, x i ≤ b i) (hb : ∀ i, 0 < b i) :
    let B := ∑ i, b i
    let p : Fin N → ℝ := fun i => b i / B
    (∀ i, 0 ≤ x i / p i ∧ x i / p i ≤ B) ∧
    ∑ i, p i * (x i / p i) = ∑ i, x i ∧
    ∑ i, p i * (x i / p i) ^ 2 ≤ B * ∑ i, x i ∧
    ∑ I : Fin s → Fin N, (∏ j, p (I j)) * ((1 / (s : ℝ)) * ∑ j, x (I j) / p (I j)) = ∑ i, x i := by
  sorry

end MetricTSPSublinear
