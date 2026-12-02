-- Prove2me | Theorems.hex_23.hex_c5.Thm_GMCPBandit_Regret_random_sample_size_chernoff
-- name    : GMCPBandit.Regret.random_sample_size_chernoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:29:06.310199+00:00
-- url     : https://prove2.me/theorems/23c5dfcf-a1b6-536d-8b6d-dcde6c6c8245
-- title:
--   Chernoff lower tail for the random sample size: $\mathbb P(n_k\le\mathbb En_k/2)\le e^{-\mathbb En_k/10}$
-- statement:
--   Run the $\epsilon$-decay random sampling method with parameter $t_0\ge0$ and $|\mathcal K|=K$ decisions: at each time $s\ge1$ a random sample is drawn when the uniform coin satisfies $V_s\le\min\{1,t_0/s\}$, and then the decision $A_s$ is chosen uniformly from $\mathcal K$, independently across times. For a decision $k$ and a horizon $T$, let $n_k(T)=|\mathcal R_k(T)|$ be the number of times $s\le T$ at which a random sample was drawn with decision $k$, and let
--   $$
--   \mu_T=\mathbb E\,n_k(T)=\sum_{s=1}^T\frac{\min\{1,t_0/s\}}{K}.
--   $$
--   Then
--   $$
--   \mathbb P\Big(n_k(T)\le\frac{\mu_T}2\Big)\le e^{-\mu_T/10}.
--   $$
--
--   Proposition 2 bounds $n_k(T)$ from below with probability $1-2/(T+1)$. This multiplicative Chernoff form gives failure probability $e^{-\mu_T/10}$, and $\mu_T\ge\frac{t_0}{K}\log\frac{T+1}{t_0+1}$. With $t_0=2C_0K$ this is at most $\big((t_0+1)/(T+1)\big)^{C_0/5}$, which is polynomially small in $T$ with an exponent that grows with $C_0$. In the proof of Theorem 1 the random-sample estimates then fail with probability $O(T^{-2})$. That makes the expected number of rounds with inaccurate first-level predictions bounded, which the analysis of the whole-sample estimator needs.
--
--   **Formalization Note** The proof writes $n_k(T)$ as the sum of the independent indicators $\mathbf 1\{V_s\le\min(1,t_0/s),\ A_s=k\}$, each with mean $\min(1,t_0/s)/K$, and applies `indep_unit_sum_tails`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 13, ε-decay random sampling and Proposition 2; p. ec1, proof of Proposition 2 ((EC.1)–(EC.8), Chernoff bound on n_k)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Lower tail of the random sample size** (Proposition 2, with a multiplicative Chernoff bound). Under
the ε-decay random sampling method with `t₀ ≥ 0`, the size `n_k = |ℛ_k(T)|` of the random sample of
decision `k` up to time `T`, whose mean is `μ_T = ∑_{s=1}^T min(1, t₀/s)/|𝒦|`, satisfies
`ℙ(n_k ≤ μ_T/2) ≤ e^{−μ_T/10}`. -/
theorem random_sample_size_chernoff {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} [NeZero K]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hVA : IsExplorationCoins P V A) (t0 : ℝ) (ht0 : 0 ≤ t0) (k : Fin K) (T : ℕ) :
    P.real {ω | ((randomSet t0 (fun s => V s ω) (fun s => A s ω) k T).card : ℝ) ≤
        (∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K) / 2} ≤
      Real.exp (-((∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K) / 10)) := by sorry

end GMCPBandit.Regret
