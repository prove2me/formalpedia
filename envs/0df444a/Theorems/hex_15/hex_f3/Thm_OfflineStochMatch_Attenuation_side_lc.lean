-- Prove2me | Theorems.hex_15.hex_f3.Thm_OfflineStochMatch_Attenuation_side_lc
-- name    : OfflineStochMatch.Attenuation.side_lc
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T06:33:51.99468+00:00
-- url     : https://prove2.me/theorems/15f3ecf7-0af0-5f12-9f40-72ac9aa5c2b5
-- title:
--   Local sub-solution condition for the Poisson bound on the side probability
-- statement:
--   This is the local (infinitesimal) form of the integrated Poisson lower bound `side_int_own`: a static inequality about one configuration of edges, which is exactly the condition that makes a Poisson potential a sub-solution along the time evolution of the side process.
--
--   Let $D$ be a finite set of edges, let $n\ge 2$ be an integer, and for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$ and
--
--   $$\kappa_f=\frac{a_f}{1-p_fa_f/2},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{(1-p_fa_f/2)^2}.$$
--
--   Let $0<c\le 1$, and set $K=\sum_{f\in D}\kappa_f$ and $\Theta=c\sum_{f\in D}r_f\kappa_f$. Assume
--
--   $$\Theta\le n-1,\qquad \sum_{f\in D}p_f\kappa_f+(1-c)\sum_{f\in D}r_f\kappa_f\le 1 .$$
--
--   Write $e_k(z)=\sum_{i<k}z^i/i!$ for the truncated exponential series, and for $D'\subseteq D$ and $k\ge 1$ let
--
--   $$V_k(D')=\int_0^1\ \sum_{F\subseteq D',\ |F|<k}\ \prod_{g\in F}v\,r_ga_g\prod_{g\in D'\setminus F}(1-v\,a_g)\,dv ,$$
--
--   which is the integrated probability that, when each edge $g\in D'$ independently fails with probability $v r_ga_g$ and kills with probability $v p_g a_g$, no edge kills and fewer than $k$ edges fail. Then
--
--   $$
--   \begin{aligned}
--   0\le{}&1-\Big(1+\sum_{f\in D}a_f\Big)\int_0^1 e^{-vK}e_n(v\Theta)\,dv+\Big(\sum_{f\in D}\dot\kappa_f\Big)\int_0^1 v\,e^{-vK}e_n(v\Theta)\,dv\\
--   &-c\Big(\sum_{f\in D}r_f\dot\kappa_f\Big)\int_0^1 v\,e^{-vK}e_{n-1}(v\Theta)\,dv+\sum_{f\in D}r_fa_f\,V_{n-1}(D\setminus\{f\}).
--   \end{aligned}
--   $$
--
--   **Role.** Condition on no edge having arrived before time $s$. Each remaining edge then looks like an edge with parameter $a_f(s)=a_f(1-s)/(1-a_fs)$ on a horizon of length $1-s$. The right-hand side above is $-H'(s)/\prod_f(1-a_fs)$ for the potential $H(s)$ comparing the true remaining integral with the Poisson value $\int_0^1e^{-vK}e_n(v\Theta)\,dv$ (with $K,\Theta$ evaluated at the current state). So this inequality at every reachable state makes $H$ nonincreasing, which yields `side_int_own`. The hypotheses are preserved along that flow, since $a_f(s)$ decreases.
--
--   **Formalization Note** $K$ and $\Theta$ are passed as variables together with their defining equations. The sum defining $V_{n-1}$ is written over the powerset of $D\setminus\{f\}$ filtered by cardinality, and the factor $1-p_fa_f/2$ is positive under the hypotheses.
-- source:
--   Own derivation (sub-solution / Dynkin argument) completing the proof of the bound (9) on the one-sided relaxed probability in Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, §3.2 pp. 11-15; local form of side_int_own

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (c : ℝ) (n : ℕ)
    (hn : 2 ≤ n) (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (hc0 : 0 < c) (hc1 : c ≤ 1) (K Θ : ℝ)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hΘn : Θ ≤ (n : ℝ) - 1)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) +
      (1 - c) * ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)) ≤ 1) :
    0 ≤ 1 - (1 + ∑ f ∈ D, a f) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      + (∑ f ∈ D, a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      - c * (∑ f ∈ D, (1 - p f) * (a f * (1 - a f) / (1 - p f * a f / 2) ^ 2)) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (n - 1), (v * Θ) ^ i / (i.factorial : ℝ))
      + ∑ f ∈ D, (1 - p f) * a f *
          ∫ v in (0 : ℝ)..1,
            ∑ F ∈ (D.erase f).powerset.filter (fun F => F.card < n - 1),
              (∏ g ∈ F, v * (1 - p g) * a g) * ∏ g ∈ D.erase f \ F, (1 - v * a g) := by sorry

end OfflineStochMatch.Attenuation
