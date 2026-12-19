-- Prove2me | Theorems.hex_37.hex_ce.Thm_PriorAgnosticAgg_RegM_kong_all_ge
-- name    : PriorAgnosticAgg.RegM_kong_all_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:57:01.936265+00:00
-- url     : https://prove2.me/theorems/37ce7060-403b-578c-85d4-f471243413da
-- title:
--   Known marginals: $\inf_{\hat\lambda\in\mathbb R}R^{\mathrm M}_{\mathrm{CI}}(f^{\hat\lambda}_{\mu})\ge0.0385$
-- statement:
--   **Known marginals: Kong et al.'s aggregator with the true prior mean has worst-case regret at least $0.0385$ for every real exponent.** In the known-marginal setting of Section 5 the aggregator can read off the prior mean $\mu$ from the experts' marginal report distributions. For a real parameter $\hat\lambda$ consider the Kong et al. (2024) aggregator of Eqn. (7) with prior estimate $\hat\mu=\mu$ (Table 6):
--   $$f^{\hat\lambda}_{\mu}(x_1,x_2)=\frac{(1-\mu)^{2\hat\lambda-1}x_1x_2}{(1-\mu)^{2\hat\lambda-1}x_1x_2+\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)}.$$
--   Let $R^{\mathrm M}_{\mathrm{CI}}$ denote the worst-case expected squared regret over all conditionally independent information structures with unknown state space $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$. Then
--   $$\inf_{\hat\lambda\in\mathbb R}R^{\mathrm M}_{\mathrm{CI}}\bigl(f^{\hat\lambda}_{\mu}\bigr)\ \ge\ \frac{385}{10000}=0.0385 .$$
--
--   Table 6 reports the grid optimum $\hat\lambda=0.8$ over $[0,1]$, with worst-case regret $0.0389$. This result shows that leaving $[0,1]$ cannot help either. For $\hat\lambda\ge1$ the aggregator over-corrects towards the prior, and the Standard Bayesian worst case ($\hat\lambda=1$, $0.0403$) only gets worse. So the family's best worst-case regret lies in $[0.0385,\,0.0389]$, far above $f_{0.656089,0.498268}$ ($\approx0.022763$, Proposition 5.3).
--
--   **Formalization Note** `RegM g C` is the platform's worst-case regret of a marginal-aware aggregator over the class `C`, valued in `EReal`; the aggregator receives expert 1's marginal `P₁` and uses its mean as $\mu$. Real powers use Lean's `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) (Kong et al. 2024 aggregator) and Table 6 (known-marginal setting, prior estimate = true μ), Section 5.1

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
universe u

namespace PriorAgnosticAgg
theorem RegM_kong_all_ge :
    (((385/10000 : ℝ)) : EReal) ≤
      ⨅ l : ℝ, RegM.{u} (fun P₁ _ => fun x₁ x₂ =>
          (1 - ∫ x, x ∂P₁) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - ∫ x, x ∂P₁) ^ (2 * l - 1) * x₁ * x₂ + (∫ x, x ∂P₁) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) Instance.IsCI := by sorry
end PriorAgnosticAgg
