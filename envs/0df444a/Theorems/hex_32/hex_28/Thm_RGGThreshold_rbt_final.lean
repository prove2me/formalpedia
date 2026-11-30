-- Prove2me | Theorems.hex_32.hex_28.Thm_RGGThreshold_rbt_final
-- name    : RGGThreshold.rbt_final
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:10:21.55005+00:00
-- url     : https://prove2.me/theorems/3228a5bd-93ef-595f-a59e-79e8b77173b8
-- title:
--   Final calculation of Lemma 7.4 (Section 8.3, spectral-free)
-- statement:
--   Fix $K,C_1>0$, $B_1\in\mathbb N$, $c_0>0$. There are $C,B,N$ such that, under the standing assumptions ($n\ge N$, $n^{-1/5}(\log n)^B\le p\le1/3$, $d\ge\max\{Cn^2p(\log n)^B,n^{12/5},n^3p^3\}$, $H\in\mathcal E_w(K)$, $v+1<n$, $W$ in $\Pi_v$), for all vectors $m,e,f$ vanishing at indices $\le v$ and satisfying, for $i>v$, the moment estimates
--
--   $$\Big|m_i-\frac{\lambda_{vi}}{\sqrt d}-\lambda_{vi}(z_p-\lambda_{vi})\langle\pi_v(w_i),\pi_v(w_v)\rangle\Big|\le\frac{C_1(\log n\log d)^{B_1}n}{d^{3/2}},\quad \Big|e_i-\frac{1+z_p\lambda_{vi}}{d}\Big|\le\frac{C_1(\log n\log d)^{B_1}\sqrt n}{d^{3/2}},\quad 0\le f_i\le\frac{C_1(\log n)^{B_1}}{d^2},$$
--
--   the weights $\kappa_{ij}=\lambda(\alpha_{sij})(\lambda(\alpha_{sij})+\alpha_{sij})d/2$ are nonnegative and there are $R,A$ with $\sum_j|M_{ij}|\le R$, $|\sum_jM_{ij}m_j|\le A$, $\delta_1:=b^2R+bA\le c_0$ ($b=10\sqrt{\log d/d}$), $4\,V_{1/2}+C_1\delta_1\delta_2\le\log4$, and
--
--   $$\sum_{i,j}M_{ij}m_im_j+V_{1/2}-\sum_{i,j}\kappa_{ij}e_ie_j+C_1\Big(\delta_1\delta_2+\sqrt{V_Y}+\big(b^4\textstyle\sum_{i,j}\kappa_{ij}\big)^2\Big)\le A_v+L_v+C(\log n)^B R(n,d,p).$$
--
--   Here $M_{ij}=\tfrac{\sqrt d}2(\lambda_{sij}+q_{sij})$ for $v<i<j$ (symmetric, zero diagonal), $V_{1/2}=2\sum_i\sigma_i^2(\sum_jM_{ij}m_j)^2+\sum_{i,j}M_{ij}^2\sigma_i^2\sigma_j^2$ with $\sigma_i^2=e_i-m_i^2$, $\delta_2=b^4\sum M_{ij}^2+b^2\sum_i(\sum_jM_{ij}m_j)^2$, $V_Y=\sum_if_i(\sum_j(\kappa_{ij}+\kappa_{ji})e_j)^2+\sum_{i,j}(\kappa_{ij}+\kappa_{ji})^2f_if_j$, $A_v$ is the boundary term of Claim 7.3, $L_v$ the one-step sum of Lemma 5.4 and $R(n,d,p)=n^{3/2}p^{1/2}/d+(n^3p^2+n^{5/2})/d^{3/2}+n^4p^2/d^2$.
--
--   This is the deterministic part of Section 8: the evaluation of $\mathbb EX+\tfrac12\operatorname{Var}X-\mathbb EY'$ (Lemmas 8.6–8.7, with $Y'$ the exact second-order term of Lemma 4.1 (6)) and the bookkeeping of all error terms using only properties (i), (ii), (iv), (v) of the weak pseudorandom class.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Lemmas 8.6, 8.7, Claims 8.5, 8.8 and the proof of Lemma 7.4, pp.29–33

import Mathlib
import Definitions.hex_2c.hex_44.Def_RGGThreshold_rbt

open MeasureTheory

namespace RGGThreshold

theorem rbt_final : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ, ∀ c₀ : ℝ, 0 < c₀ →
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    ∀ v : Fin n, v.val + 1 < n → ∀ W : Fin n → Fin n → ℝ, projWn d v.val W →
    ∀ m e f : Fin n → ℝ, (∀ i, ¬ v < i → m i = 0 ∧ e i = 0 ∧ f i = 0) →
    (∀ i, v < i → |m i - (lam p H v i / Real.sqrt d +
        lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v)| ≤
      C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d)) →
    (∀ i, v < i → |e i - (1 + zp p * lam p H v i) / d| ≤
      C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n / (d * Real.sqrt d)) →
    (∀ i, v < i → 0 ≤ f i ∧ f i ≤ C₁ * Real.log n ^ B₁ / (d : ℝ) ^ 2) →
    (∀ i j, 0 ≤ rbtKap p d H v W i j) ∧
    ∃ R Aa : ℝ, (∀ i, ∑ j, |rbtM p d H v W i j| ≤ R) ∧
      (∀ i, |∑ j, rbtM p d H v W i j * m j| ≤ Aa) ∧
      rbtB d ^ 2 * R + rbtB d * Aa ≤ c₀ ∧
      4 * qfHalfVar (rbtM p d H v W) m e +
          C₁ * (rbtB d ^ 2 * R + rbtB d * Aa) * qfDelta2 (rbtM p d H v W) m (rbtB d) ≤ Real.log 4 ∧
      qfMean (rbtM p d H v W) m + qfHalfVar (rbtM p d H v W) m e - qfMeanY (rbtKap p d H v W) e +
          C₁ * ((rbtB d ^ 2 * R + rbtB d * Aa) * qfDelta2 (rbtM p d H v W) m (rbtB d) +
            Real.sqrt (qfVarY (rbtKap p d H v W) e f) +
            (rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j) ^ 2) ≤
        Avert p H v W + lsumStep p d H v + C * Real.log n ^ B * Rerr n d p := by sorry

end RGGThreshold
