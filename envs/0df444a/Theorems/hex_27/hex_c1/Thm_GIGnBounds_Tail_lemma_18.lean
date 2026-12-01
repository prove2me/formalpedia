-- Prove2me | Theorems.hex_27.hex_c1.Thm_GIGnBounds_Tail_lemma_18
-- name    : GIGnBounds.Tail.lemma_18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:27:04.646936+00:00
-- url     : https://prove2.me/theorems/27c13dc6-b0b9-5e10-ab6a-362febf23b81
-- title:
--   Lemma 18 (Longnecker–Serfling) — maximal inequality for partial sums from block tail bounds
-- statement:
--   This is the Longnecker–Serfling maximal inequality, in the variant stated as Lemma 18 of Li–Goldberg.
--
--   Let $X_1,\dots,X_L$ be a completely general sequence of random variables on a probability space $(\Omega,\mathcal F,\mathbb P)$ (no independence or stationarity is assumed). Suppose that for some fixed constants $\gamma>1$, $\nu\ge\gamma$ and $C>0$ the following condition holds:
--
--   (i) for all $x>0$ and all integers $1\le i\le j\le L$,
--   $$\mathbb P\Big(\Big|\sum_{k=i}^{j}X_k\Big|\ge x\Big)\le\big(C(j-i+1)\big)^{\gamma}x^{-\nu}.$$
--
--   Then for all $x>0$,
--   $$\mathbb P\Big(\max_{i\in\{1,\dots,L\}}\Big|\sum_{k=1}^{i}X_k\Big|\ge x\Big)\le 2.25\times2^{\gamma}\times\Big(\frac{2(\nu+1)}{\gamma-1}\Big)^{\nu+1}(CL)^{\gamma}x^{-\nu}.$$
--
--   The inequality converts tail bounds for partial sums over arbitrary blocks into a tail bound for the maximum of the partial sums. In the paper it is the common tool behind Lemmas 12 and 13, which control the supremum of the centred pooled renewal process $nt-\sum_{i=1}^nN_{e,i}(t)$ over integer times and over short time intervals.
--
--   **Formalization Note** The random variables are arbitrary functions $X:\mathbb N\to\Omega\to\mathbb R$ (only $X_1,\dots,X_L$ matter); probabilities are `P.real` of the corresponding sets, so no measurability hypothesis is needed. The event $\{\max_i|\sum_{k\le i}X_k|\ge x\}$ is written as $\{\exists i\in\{1,\dots,L\},\ x\le|\sum_{k=1}^iX_k|\}$, and $(C(j-i+1))^\gamma$, $x^{-\nu}$ are real powers.
-- source:
--   Y. Li and D. A. Goldberg, Simple and explicit bounds for multi-server queues with 1/(1−ρ) scaling, arXiv:1706.04628v3, https://arxiv.org/abs/1706.04628v3, supplemental appendix §8.11.1, p. 66, Lemma 18 (variant of Longnecker and Serfling [98], Theorem 2)

import Mathlib

open MeasureTheory

namespace GIGnBounds.Tail

theorem lemma_18 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L : ℕ) (X : ℕ → Ω → ℝ) (γ ν C : ℝ) (hγ : 1 < γ) (hνγ : γ ≤ ν) (hC : 0 < C)
    (h : ∀ x : ℝ, 0 < x → ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ L →
      P.real {ω | x ≤ |∑ k ∈ Finset.Icc i j, X k ω|} ≤ (C * ((j : ℝ) - i + 1)) ^ γ * x ^ (-ν))
    (x : ℝ) (hx : 0 < x) :
    P.real {ω | ∃ i ∈ Finset.Icc 1 L, x ≤ |∑ k ∈ Finset.Icc 1 i, X k ω|} ≤
      9 / 4 * 2 ^ γ * (2 * (ν + 1) / (γ - 1)) ^ (ν + 1) * (C * L) ^ γ * x ^ (-ν) := by sorry

end GIGnBounds.Tail
