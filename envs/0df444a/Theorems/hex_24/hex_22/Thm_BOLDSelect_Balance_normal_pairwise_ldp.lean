-- Prove2me | Theorems.hex_24.hex_22.Thm_BOLDSelect_Balance_normal_pairwise_ldp
-- name    : BOLDSelect.Balance.normal_pairwise_ldp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:07:33.76017+00:00
-- url     : https://prove2.me/theorems/242228c7-156c-5004-acc9-bb2b95b2f17a
-- title:
--   Normal case of (3): the pairwise error probability decays at rate $\Gamma_x$
-- statement:
--   For normal sampling distributions, the probability of a wrong pairwise comparison decays exponentially at exactly the rate $\Gamma_x$ of equation (4). This is equation (3) of the source in the normal case.
--
--   Let $m>0$ and $s>0$. For $n\ge1$ let $Z_n\sim\mathcal N(m,s/n)$. Then
--
--   $$
--   \lim_{n\to\infty}-\frac1n\log\mathbb P(Z_n<0)=\frac{m^2}{2s}.
--   $$
--
--   In the setting of the source, take a static allocation with $N^n_{x^*}=\alpha_{x^*}n$ and $N^n_x=\alpha_xn$, and normal samples with means $\mu_{x^*}>\mu_x$ and variances $\lambda_{x^*}^2,\lambda_x^2$. The difference of sample means $\theta^n_{x^*}-\theta^n_x$ is exactly $\mathcal N(m,s/n)$, with
--
--   $$
--   m=\mu_{x^*}-\mu_x,\qquad s=\frac{\lambda_{x^*}^2}{\alpha_{x^*}}+\frac{\lambda_x^2}{\alpha_x}.
--   $$
--
--   So the theorem says
--
--   $$
--   -\lim_{n\to\infty}\frac1n\log\mathbb P\big(\theta^n_{x^*}<\theta^n_x\big)=\frac{(\mu_{x^*}-\mu_x)^2}{2\left(\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x\right)},
--   $$
--
--   which is the normal value of $\Gamma_x(\alpha_{x^*},\alpha_x;\mu)$ given by (4), as in Example 1 of Glynn and Juneja (2004). The source introduces $\Gamma_x$ through the limit (3) (p. 3370), and the whole BOLD construction is based on equalising these pairwise rates.
--
--   **Formalization Note** $\mathcal N(m,s/n)$ is Mathlib's `gaussianReal m (s / n)` with `s : ℝ≥0`, and $\mathbb P(Z_n<0)$ is its real-valued measure of $(-\infty,0)$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, equations (3)-(4), p. 3370, and the normal example, p. 3371 (Example 1 of Glynn and Juneja 2004).

import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem normal_pairwise_ldp (m : ℝ) (hm : 0 < m) (s : ℝ≥0) (hs : s ≠ 0) :
    Tendsto (fun n : ℕ => -Real.log ((gaussianReal m (s / n)).real (Iio 0)) / n) atTop
      (𝓝 (m ^ 2 / (2 * s))) := by sorry

end BOLDSelect.Balance
