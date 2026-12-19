-- Prove2me | Theorems.hex_38.hex_1c.Thm_PriorAgnosticAgg_binRegret_kong_known_marginal_family_ge
-- name    : PriorAgnosticAgg.binRegret_kong_known_marginal_family_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:19:55.065458+00:00
-- url     : https://prove2.me/theorems/381ce16b-3bea-538d-b756-bc0ebbdbbba4
-- title:
--   Known marginals: one CI instance gives every Kong et al. aggregator (true $\mu$) regret at least $0.0385$
-- statement:
--   **One instance on which every Kong et al. aggregator with the true prior mean has regret at least $0.0385$.** In the known-marginal setting (Section 5) the aggregator can recover the prior mean $\mu$. Kong et al.'s rule, Eqn. (7) with prior estimate $\hat\mu=\mu$, is
--   $$f^{\hat\lambda}_{\mu}(x_1,x_2)=\frac{(1-\mu)^{2\hat\lambda-1}x_1x_2}{(1-\mu)^{2\hat\lambda-1}x_1x_2+\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)},\qquad \hat\lambda\in[0,1].$$
--   Consider the conditionally independent binary-signal structure with $\Theta=\{\tfrac{13}{40},1\}$ and prior $\Pr[\theta=1]=\tfrac9{20}$, so that $\mu=\tfrac{503}{800}$. Expert 1's signal is high with probability $\tfrac78$ in state $\tfrac{13}{40}$ and $0$ in state $1$; expert 2's signal is high with probability $\tfrac18$ in state $\tfrac{13}{40}$ and $1$ in state $1$. Then for every $\hat\lambda\in[0,1]$,
--   $$\mathrm{binRegret}\bigl(f^{\hat\lambda}_{\mu};\ \tfrac{13}{40},1,\tfrac9{20},\tfrac78,0,\tfrac18,1\bigr)\ \ge\ \frac{385}{10000}=0.0385 .$$
--
--   On this instance every aggregate is $1/(1+y\,O)$ with the single parameter $y=(503/297)^{2\hat\lambda-1}$, where $O$ is the product of the report odds. The minimum over $\hat\lambda$ is $\approx0.038602$, attained near $\hat\lambda\approx0.39$.
--
--   **Formalization Note** The aggregator's prior argument is written as $(1-\lambda)\theta_1+\lambda\theta_2$ with the instance's values, matching the known-marginal realization lemma.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) (Kong et al. 2024 aggregator) and Table 6 (known-marginal setting, prior estimate = true μ), Section 5.1

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_kong_known_marginal_family_ge (l : ℝ) (hl : l ∈ Set.Icc (0:ℝ) 1) :
    (77/2000:ℝ) ≤ binRegret (fun x₁ x₂ =>
        (1 - ((1 - 9/20) * (13/40) + 9/20 * 1)) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - ((1 - 9/20) * (13/40) + 9/20 * 1)) ^ (2 * l - 1) * x₁ * x₂ +
          ((1 - 9/20) * (13/40) + 9/20 * 1) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      (13/40) 1 (9/20) (7/8) 0 (1/8) 1 := by sorry
end PriorAgnosticAgg
