-- Prove2me | Theorems.hex_28.hex_db.Thm_CarbonPricingTraffic_corollary_4_3_factor_sublinear
-- name    : CarbonPricingTraffic.corollary_4_3_factor_sublinear
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:09:41.033087+00:00
-- url     : https://prove2.me/theorems/28db1622-b5b9-5f43-8e21-8ee0edf125e4
-- title:
--   The smoothness relaxation factor $1/(1-\beta(d))$ is at most $1+d/\log(d+1)$, hence sublinear
-- statement:
--   Let $\beta(d)=d/(d+1)^{(d+1)/d}$ for $d>0$ be the smoothness constant of Corollary 4.3, so that externalities that are polynomials of degree at most $d$ admit the budget relaxation factor $1/(1-\beta(d))$. Then:
--
--   1. For every $d>0$,
--   $$
--   \frac{1}{1-\beta(d)}\ \le\ 1+\frac{d}{\log(d+1)}.
--   $$
--   2. Consequently the factor is sublinear in the degree:
--   $$
--   \lim_{d\to\infty}\frac{1}{d}\cdot\frac{1}{1-\beta(d)}=0 .
--   $$
--
--   This makes precise the remark preceding Corollary 4.3 that the fixed-point (smoothness) argument gives an implementability factor that is sublinear in the maximum degree, in contrast to the linear factor $d+1$ of the convex-programming construction.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 23 (text before Corollary 4.3: 'an implementability factor that is sublinear in the maximum degree') and Corollary 4.3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **The smoothness relaxation factor is sublinear in the degree** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 23: "an implementability
factor that is sublinear in the maximum degree", and Corollary 4.3). With
`β(d) = d / (d+1)^{(d+1)/d}`, for every `d > 0`
`1/(1 - β(d)) ≤ 1 + d / log(d + 1)`, and consequently `1/(1 - β(d)) = o(d)` as `d → ∞`. -/
theorem corollary_4_3_factor_sublinear :
    (∀ d : ℝ, 0 < d → 1 / (1 - betaFn d) ≤ 1 + d / Real.log (d + 1)) ∧
      Filter.Tendsto (fun d : ℝ => (1 / (1 - betaFn d)) / d) Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
