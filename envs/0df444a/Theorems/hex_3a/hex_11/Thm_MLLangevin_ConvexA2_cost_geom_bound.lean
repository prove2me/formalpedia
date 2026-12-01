-- Prove2me | Theorems.hex_3a.hex_11.Thm_MLLangevin_ConvexA2_cost_geom_bound
-- name    : MLLangevin.ConvexA2.cost_geom_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:50:15.484178+00:00
-- url     : https://prove2.me/theorems/3a11ebb1-52be-58e8-86dd-7ef63cea13f5
-- title:
--   Cost of the multilevel estimator with horizons $T_r = c\,2^{-3r/2}$ (proof of (21))
-- statement:
--   Let $R\in\mathbb N$, $\gamma_0>0$ and $c\ge 0$, and consider the geometrically decreasing horizons
--
--   $$T_r = c\,2^{-\frac32 r},\qquad r=0,1,\dots,R,$$
--
--   together with the steps $\gamma_r=\gamma_0 2^{-r}$. Then the complexity $\mathcal C(\mathcal Y)=\frac{T_0}{\gamma_0}+\sum_{r=1}^R\Big(\frac{T_r}{\gamma_r}+\frac{T_r}{\gamma_{r-1}}\Big)$ of the multilevel occupation measure (7) satisfies
--
--   $$\mathcal C(\mathcal Y)\le \frac{\frac12+\sqrt2}{\sqrt2-1}\,\frac{c}{\gamma_0}.$$
--
--   This is the complexity computation behind (21) in Theorem 2.3 (case $\mathfrak a=2$, where $\mathfrak c_{\mathfrak a}=1+\frac32(2^{1/2}-1)^{-1}$): with $c=\Upsilon_2^2\log(\gamma_0^{-1})\alpha^{-1}\varepsilon^{-2}$ it gives exactly the cost bound of Theorem 2.3.
--
--   **Formalization Note** The cost is the platform's `cost R γ₀ T`, i.e. $T_0/\gamma_0+\sum_{r=1}^R (T_r/(\gamma_0/2^r)+T_r/(\gamma_0/2^{r-1}))$; the horizons are written with the real power $2^{-(3/2)r}$.
-- source:
--   Egéa–Panloup, Multilevel-Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, p. 20 (cost identity before Step 1, eq. (28)) and p. 36 (proof of Theorem 2.3, value of C_2 giving (21)).

import Mathlib
import Definitions.hex_5e.hex_09.Def_MLLangevin_ConvexA2_Multilevel

open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal

namespace MLLangevin.ConvexA2

theorem cost_geom_bound (R : ℕ) (γ₀ c : ℝ) (hγ₀ : 0 < γ₀) (hc : 0 ≤ c) :
    cost R γ₀ (fun r : ℕ => c * (2 : ℝ) ^ (-(3 / 2) * (r : ℝ)))
      ≤ (1 / 2 + Real.sqrt 2) / (Real.sqrt 2 - 1) * (c / γ₀) := by sorry

end MLLangevin.ConvexA2
