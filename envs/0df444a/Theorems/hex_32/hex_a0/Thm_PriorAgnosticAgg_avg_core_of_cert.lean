-- Prove2me | Theorems.hex_32.hex_a0.Thm_PriorAgnosticAgg_avg_core_of_cert
-- name    : PriorAgnosticAgg.avg_core_of_cert
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:43:31.787592+00:00
-- url     : https://prove2.me/theorems/32a0cbe6-68ae-5c10-a327-ba7f9f67e2e1
-- title:
--   Simple averaging: certificate conditions imply the per-profile bound
-- statement:
--   **Concavity reduction for the simple-averaging certificate.** Let $0<\lambda\le\tfrac12$, $s=\lambda(1-\lambda)$, and suppose $\mathrm{avgCert}(\lambda,\alpha,\gamma)$ holds ([definition](p2m:definition/8fa4fbf9-1933-5b58-8d0d-ea7e0f8d80e4)). Then for all $x,y\in[-\lambda,1-\lambda]$,
--   $$\Bigl(\frac{(x+y)(xy-s)}2-(1-2\lambda)xy\Bigr)^2\ \le\ s\,(s+xy)\Bigl(\tfrac1{16}+\alpha(x+y)+\gamma xy\Bigr).$$
--
--   Here $x,y$ are the two experts' posteriors of the high state minus the prior at one signal profile. The left side divided by $s(s+xy)$ is the profile's contribution to the regret of simple averaging, per unit of the product of the experts' marginal signal probabilities. The theorem thus reduces a two-variable inequality on a square to three one-parameter families of extreme configurations.
-- source:
--   arXiv:2604.24517v2, Table 2 and Table 4 (Simple Averaging, worst-case regret 0.0625); proof of Theorem 3.2 (binary-signal regret L(f | Θ, π))

import Mathlib
import Definitions.hex_8f.hex_a4.Def_PriorAgnosticAgg_avgCert

namespace PriorAgnosticAgg
theorem avg_core_of_cert (l α γ x y : ℝ) (hl0 : 0 < l) (hl1 : l ≤ 1/2) (hC : avgCert l α γ)
    (hx0 : -l ≤ x) (hx1 : x ≤ 1 - l) (hy0 : -l ≤ y) (hy1 : y ≤ 1 - l) :
    ((x + y) * (x * y - l * (1 - l)) / 2 - (1 - 2 * l) * (x * y)) ^ 2
      ≤ l * (1 - l) * (l * (1 - l) + x * y) * (1/16 + α * (x + y) + γ * (x * y)) := by sorry
end PriorAgnosticAgg
