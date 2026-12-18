-- Prove2me | Theorems.hex_21.hex_8d.Thm_PriorAgnosticAgg_known_bayes_two_forms
-- name    : PriorAgnosticAgg.known_bayes_two_forms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:57:28.626904+00:00
-- url     : https://prove2.me/theorems/218d8fad-10dc-5c67-8a42-54a533bd2aac
-- title:
--   The two forms of the known-state Bayesian forecast $g(\mu,x_1,x_2)$
-- statement:
--   In the known-state benchmark $\Theta=\{0,1\}$ with conditionally independent signals, the omniscient aggregator who knows the prior mean $\mu$ outputs the forecast $g(\mu,x_1,x_2)$, which the source writes in two equivalent ways. For reports $x_1,x_2\in(0,1)$ and prior mean $\mu\in(0,1)$,
--   $$\frac{x_1x_2(1-\mu)}{x_1x_2(1-\mu)+(1-x_1)(1-x_2)\mu}=\frac{1}{1+\Big(\frac{1-x_1}{x_1}\Big)\Big(\frac{1-x_2}{x_2}\Big)\cdot\frac{\mu}{1-\mu}} .$$
--
--   The first form is a normalized product of likelihoods. The second exhibits the forecast as a logistic function of the summed log-odds of the reports minus the prior log-odds. The baselines of Table 2 (Average Prior, Heuristic Prior) are obtained by substituting an estimate $\hat\mu$ for $\mu$ in $g$.
-- source:
--   arXiv:2604.24517v2, Section 3.2, display defining g(mu, x1, x2), p. 12

import Mathlib

namespace PriorAgnosticAgg
theorem known_bayes_two_forms (μ x₁ x₂ : ℝ) (hμ : μ ∈ Set.Ioo (0:ℝ) 1) (h₁ : x₁ ∈ Set.Ioo (0:ℝ) 1)
    (h₂ : x₂ ∈ Set.Ioo (0:ℝ) 1) :
    x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)
      = 1 / (1 + ((1 - x₁) / x₁) * ((1 - x₂) / x₂) * (μ / (1 - μ))) := by sorry
end PriorAgnosticAgg
