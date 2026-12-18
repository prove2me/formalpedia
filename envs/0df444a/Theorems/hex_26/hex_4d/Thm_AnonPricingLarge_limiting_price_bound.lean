-- Prove2me | Theorems.hex_26.hex_4d.Thm_AnonPricingLarge_limiting_price_bound
-- name    : AnonPricingLarge.limiting_price_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:13.509239+00:00
-- url     : https://prove2.me/theorems/264d9fd1-1086-5b28-ae6f-29f9fd27ca7c
-- title:
--   Ex ante bound at an arbitrary cutoff price
-- statement:
--   For positive integer supply $k$ and every normalized price $a>1/k$, the limiting worst-case revenue ratio satisfies
--   $$\rho(k)\le ka+a\int_a^\infty\lambda^*_k(x)\,\frac{dx}{x}.$$
--   Here the intensity at $x$ is the unique one at which the capped Poisson mean is $1/x$. Optimizing the cutoff gives the ex ante bound.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Section 3.3, equations (2), (7), (11) and the ex ante relaxation, pp. 15–16. Auxiliary inequality prior to optimizing the cutoff.

import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Definitions.hex_ea.hex_47.Def_AnonPricingLarge_V1
import Definitions.hex_c3.hex_0a.Def_AnonPricingLarge_lamStar
open AnonPricingLarge MeasureTheory Set
open scoped ENNReal

theorem AnonPricingLarge.limiting_price_bound (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (ha : 1/(k:ℝ) < a) :
    rho k ≤ ENNReal.ofReal (a*k+a*(∫ z in Ioi a, lamStar k z/z)) := by sorry
