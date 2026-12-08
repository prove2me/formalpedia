-- Prove2me | Theorems.hex_27.hex_54.Thm_OfflineStochMatch_Attenuation_side_lc_two_phi_nonneg
-- name    : OfflineStochMatch.Attenuation.side_lc_two_phi_nonneg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:32:30.088499+00:00
-- url     : https://prove2.me/theorems/27543469-883c-5012-9a02-47abe880784c
-- title:
--   Second-order coefficient of the patience-two local inequality is nonnegative
-- statement:
--   This is the positivity of the second-order (Poisson-limit) coefficient of the patience-two local inequality `side_lc_two` in the range $R\le 1$.
--
--   For $K\ge 0$ and $k\in\{0,1,2\}$ put
--   $$J_k(K)=\int_0^1 v^k e^{-vK}\,dv .$$
--   Let $0\le R\le 1$ and $R\le K\le R+1$. Then for every real $p$,
--   $$
--   \varphi(p;K,R)=\frac{p^2}{2}J_0(K)+\Big(1-2p+Rp+\frac{p^2}{2}\Big)J_1(K)+R\Big(\frac p2-\frac32\Big)J_2(K)\ \ge\ 0 .
--   $$
--
--   **Role.** Take a configuration of many tiny edges with total masses $K=\sum_f\kappa_f$ and $R=\sum_f(1-p_f)\kappa_f$, where $R\le 1$, so that $c=1$ and $\Theta=R$. The first-order terms of the local inequality cancel exactly, and the left-hand side of `side_lc_two` equals $\sum_f a_f^2\,\varphi(p_f;K,R)+O(\sum_f a_f^3)$. So this theorem is exactly the statement that the inequality holds to second order in the Poisson limit. It is tight: the minimum of $\varphi$ is about $0.0045$, attained near $R=K=1$, $p\approx0.2$. The hypotheses $R\le K\le R+1$ are those implied by the budget condition when $c=1$.
--
--   **Formalization Note.** The integrals $J_0,J_1,J_2$ are written explicitly as interval integrals over $[0,1]$.
-- source:
--   Brubach, Grammel, Ma, Srinivasan, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1; second-order (Poisson-limit) expansion of side_lc_two in this mission's decomposition

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_phi_nonneg (p K R : ℝ) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hRK : R ≤ K) (hK : K ≤ R + 1) :
    0 ≤ p ^ 2 / 2 * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + (1 - 2 * p + R * p + p ^ 2 / 2) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))
      + R * (p / 2 - 3 / 2) * (∫ v in (0 : ℝ)..1, v ^ 2 * Real.exp (-(v * K))) := by sorry

end OfflineStochMatch.Attenuation
