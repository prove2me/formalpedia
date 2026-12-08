-- Prove2me | Theorems.hex_2f.hex_91.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_env_rkB
-- name    : OfflineStochMatch.Attenuation.side_lc_two_step_env_rkB
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:34:53.004581+00:00
-- url     : https://prove2.me/theorems/2f9164c1-8f87-5c96-bba6-fe4a92247843
-- title:
--   Patience-two explicit endpoint inequality at $K=\kappa$ (chord companion)
-- statement:
--   This is the lower-endpoint companion of `side_lc_two_step_env_rkA`.
--
--   Let $p\in[0,1]$ and $10^{-5}<a\le e^{-p/2}$, and write $r=1-p$, $q=1-pa/2$, $\kappa=a/q$, $\dot\kappa=a(1-a)/q^2$ and $K_1=1+r\kappa$. Then
--   $$
--   0\le\int_0^1 r\,(a-\kappa e^{-v\kappa})\,dv+(\kappa-a)\int_0^1e^{-vK_1}(1+r\kappa v)\,dv-(\kappa-\dot\kappa)\int_0^1e^{-v\kappa}\,(pv+r\kappa v^2)\,dv.
--   $$
--
--   **Role.** For $K=(1-t)\kappa+tK_1$ with $t\in[0,1]$, convexity of $K\mapsto e^{-vK}$ gives $e^{-vK}\le(1-t)e^{-v\kappa}+te^{-vK_1}$, and monotonicity gives $e^{-vK}\ge e^{-vK_1}$. Applying the first bound to the negative part of the correction term and the second to its positive part, and using that the $[0,p/2]$ error term is convex in $K-\kappa$ and vanishes at $K=\kappa$, the expression of `side_lc_two_step_env_rk` at $K$ is at least $(1-t)$ times the present expression plus $t$ times the expression of `side_lc_two_step_env_rkA`. Numerically the right-hand side divided by $a^2$ is at least about $0.038$.
--
--   **Formalization Note.** The last integral is written as $\int v e^{-v\kappa}(1+r\kappa v)-r\int ve^{-v\kappa}$, matching the parent statement.
-- source:
--   Brubach, Grammel, Ma, Srinivasan, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1 (attenuation analysis of the patience-two side probability); endpoint of side_lc_two_step_env_rk in this mission's decomposition

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_step_env_rkB (a p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 1 / 100000 < a) (ha1 : a ≤ Real.exp (-(p / 2))) :
    0 ≤ (∫ v in (0 : ℝ)..1, (1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2))))))
      + ((a / (1 - p * a / 2) - a) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * (1 + (1 - p) * (a / (1 - p * a / 2))))) * (1 + v * ((1 - p) * (a / (1 - p * a / 2)))))
          - (a / (1 - p * a / 2) - a * (1 - a) / (1 - p * a / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * (a / (1 - p * a / 2)))) * (1 + v * ((1 - p) * (a / (1 - p * a / 2)))))
              - (1 - p) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * (a / (1 - p * a / 2))))))) := by sorry

end OfflineStochMatch.Attenuation
