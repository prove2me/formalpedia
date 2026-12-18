-- Prove2me | Theorems.hex_0f.hex_17.Thm_PriorAgnosticAgg_bayes_plausibility
-- name    : PriorAgnosticAgg.bayes_plausibility
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:52:43.332191+00:00
-- url     : https://prove2.me/theorems/0f176922-9701-5fe8-82fd-0c85686a3c84
-- title:
--   Bayes plausibility: each marginal forecast distribution has mean $\mu$
-- statement:
--   Fix a binary state space $\Theta=\{\theta_1\le\theta_2\}\subset[0,1]$ with prior $\lambda$ and prior mean $\mu=\mathbb E_{\theta\sim\lambda}[\theta]$, and an arbitrary information structure $\pi$. For $i\in\{1,2\}$ let $P_i$ be expert $i$'s marginal forecast distribution, i.e. the law of the report $x_i(s_i)=\mathbb E[\theta\mid s_i]$. Then
--   $$\int x\,\mathrm dP_1(x)=\mu=\int x\,\mathrm dP_2(x).$$
--
--   This is Bayes plausibility: on average, a Bayesian expert's posterior forecast equals the prior. It is the reason a marginal-aware aggregator can identify the prior mean from either expert's marginal forecast distribution (Section 1.1 and Section 5). The generalized log-odds aggregator $f_{\alpha,\gamma}$ of Proposition 5.3 uses exactly this inferred prior mean.
--
--   **Formalization Note** $P_i$ is `I.reportLaw i`, the pushforward of the instance's law $\pi$ under the report, and $\mu$ is written as $\int\theta\,\mathrm d\pi$.
-- source:
--   arXiv:2604.24517v2, Section 1.1 (p. 4, 'pins down the prior mean via Bayes plausibility') and Section 5 (p. 19, inferred prior mean)

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem bayes_plausibility (I : Instance.{u}) :
    ∫ x, x ∂I.reportLaw₁ = ∫ p, I.theta p ∂I.law ∧ ∫ x, x ∂I.reportLaw₂ = ∫ p, I.theta p ∂I.law := by sorry
end PriorAgnosticAgg
