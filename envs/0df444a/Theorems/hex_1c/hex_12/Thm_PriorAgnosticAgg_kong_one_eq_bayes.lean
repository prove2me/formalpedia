-- Prove2me | Theorems.hex_1c.hex_12.Thm_PriorAgnosticAgg_kong_one_eq_bayes
-- name    : PriorAgnosticAgg.kong_one_eq_bayes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:23:39.49502+00:00
-- url     : https://prove2.me/theorems/1c1253b3-8423-5913-befb-3fbe4fc99595
-- title:
--   Kong et al.'s aggregator (7) at $\hat\lambda=1$ is the Bayesian aggregator $g(\hat\mu,x_1,x_2)$
-- statement:
--   Kong et al. (2024) propose the parameterized aggregator of Eq. (7): for reports $(x_1,x_2)$, a prior proxy $\hat\mu\in[0,1]$ and a parameter $\hat\lambda\in[0,1]$,
--   $$f^{\hat\lambda}_{ap}(x_1,x_2)=\frac{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2}{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2+\hat\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)} .$$
--   At $\hat\lambda=1$ this formula is exactly the known-state Bayesian aggregator with prior $\hat\mu$:
--   $$f^{1}_{ap}(x_1,x_2)=\frac{x_1x_2(1-\hat\mu)}{x_1x_2(1-\hat\mu)+(1-x_1)(1-x_2)\hat\mu}=g(\hat\mu,x_1,x_2).$$
--
--   With the proxy $\hat\mu=\frac{x_1+x_2}{2}$, Kong et al.'s scheme at $\hat\lambda=1$ therefore coincides with the Average Prior scheme of Arieli et al. (2018). This explains why the two rows of Table 4 have the same worst-case regret $0.0260$.
--
--   **Formalization Note** The exponent $2\hat\lambda-1$ is a real power (`Real.rpow`), evaluated at $\hat\lambda=1$.
-- source:
--   arXiv:2604.24517v2, Section 3.3 'Compare to other aggregation schemes', p. 16, and Eq. (7), p. 13; Table 4

import Mathlib

namespace PriorAgnosticAgg
theorem kong_one_eq_bayes (μ x₁ x₂ : ℝ) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) ^ (2 * (1:ℝ) - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * (1:ℝ) - 1) * x₁ * x₂ + μ ^ (2 * (1:ℝ) - 1) * (1 - x₁) * (1 - x₂))
      = x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ) := by sorry
end PriorAgnosticAgg
