-- Prove2me | Theorems.hex_05.hex_92.Thm_AnonPricingLarge_limiting_ex_ante_bound
-- name    : AnonPricingLarge.limiting_ex_ante_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:49:01.626261+00:00
-- url     : https://prove2.me/theorems/05923a4e-3a06-5739-960e-edb6c5ef0153
-- title:
--   Ex ante upper bound for the limiting market
-- statement:
--   For every positive integer supply $k$, the worst-case optimal-to-anonymous revenue ratio in the limit of large quasi-regular markets satisfies
--   $$\rho(k)\le \mathrm{EAR}^*_k.$$
--   The right-hand side is $R^*_k(\alpha_k)$ for the extremal first-order statistic defined by equation (7). This is the step that compares the economic optimization with the one-dimensional benchmark.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Section 3.3, ex ante relaxation, pp. 15–16, and the first inequality in equation (13), p. 17.

import Definitions.hex_4e.hex_fb.Def_AnonPricingLarge_earStar
import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
open AnonPricingLarge

theorem AnonPricingLarge.limiting_ex_ante_bound (k : ℕ) (hk : 1 ≤ k) : rho k ≤ ENNReal.ofReal (earStar k) := by sorry
