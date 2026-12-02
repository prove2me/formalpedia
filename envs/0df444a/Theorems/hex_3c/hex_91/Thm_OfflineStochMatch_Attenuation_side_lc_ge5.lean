-- Prove2me | Theorems.hex_3c.hex_91.Thm_OfflineStochMatch_Attenuation_side_lc_ge5
-- name    : OfflineStochMatch.Attenuation.side_lc_ge5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T15:44:17.627792+00:00
-- url     : https://prove2.me/theorems/3c91c1d2-f32e-57dc-8845-7417d25d20b2
-- title:
--   Patience-$n\ge5$ local inequality
-- statement:
--   This is the case of patience $n\ge5$ of the local sub-solution inequality `side_lc_cstar` at the critical discount (equivalently, `side_lc_ge3` restricted to $n\ge5$).
--
--   Let $D$ be a finite set of edges, let $n\ge 5$ be an integer, and for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$ and
--
--   $$\kappa_f=\frac{a_f}{1-p_fa_f/2},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{(1-p_fa_f/2)^2}.$$
--
--   Let $K=\sum_{f\in D}\kappa_f$ and $R=\sum_{f\in D}r_f\kappa_f$. Let $c^*=\min\{1,(n-1)/R\}$ and $\Theta=c^*R$, and assume $\sum_{f\in D}p_f\kappa_f+(1-c^*)R\le1$. With $e_k(z)=\sum_{i<k}z^i/i!$ and, for $D'\subseteq D$,
--
--   $$V_k(D')=\int_0^1\ \sum_{F\subseteq D',\ |F|<k}\ \prod_{g\in F}v\,r_ga_g\prod_{g\in D'\setminus F}(1-v\,a_g)\,dv ,$$
--
--   we have
--
--   $$
--   \begin{aligned}
--   0\le{}&1-\Big(1+\sum_{f\in D}a_f\Big)\int_0^1 e^{-vK}e_n(v\Theta)\,dv+\Big(\sum_{f\in D}\dot\kappa_f\Big)\int_0^1 v\,e^{-vK}e_n(v\Theta)\,dv\\
--   &-c^*\Big(\sum_{f\in D}r_f\dot\kappa_f\Big)\int_0^1 v\,e^{-vK}e_{n-1}(v\Theta)\,dv+\sum_{f\in D}r_fa_f\,V_{n-1}(D\setminus\{f\}).
--   \end{aligned}
--   $$
--
--   **Role.** Together with `side_lc_ge3_n34_pf`, which covers $n\in\{3,4\}$, this gives `side_lc_ge3`. Replacing $V_{n-1}$ by its Poisson lower bound from Lemma 4 is too lossy for $n\ge5$ (the resulting inequality fails near the threshold $\sum_{g\ne f}r_ga_g/(1-p_ga_g)\approx n-2$), so a proof has to keep the Bernoulli structure. Numerically the inequality holds with relative slack of a few percent of the last term.
--
--   **Formalization Note** $R$, $c^*$, $K$ and $\Theta$ are passed as variables together with their defining equations; $c^*$ is written with an `if`.
-- source:
--   Own derivation; part of the Dynkin (sub-solution) argument completing the bound (9) on the one-sided relaxed probability in Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Section 3.2, pp. 11-15

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_ge5 {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (n : ℕ)
    (hn : 5 ≤ n) (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ (n : ℝ) - 1 then 1 else ((n : ℝ) - 1) / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1) :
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
