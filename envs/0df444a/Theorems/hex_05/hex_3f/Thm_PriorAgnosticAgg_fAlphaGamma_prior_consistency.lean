-- Prove2me | Theorems.hex_05.hex_3f.Thm_PriorAgnosticAgg_fAlphaGamma_prior_consistency
-- name    : PriorAgnosticAgg.fAlphaGamma_prior_consistency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:43:15.024993+00:00
-- url     : https://prove2.me/theorems/053f1de3-f9e9-5eba-97b3-7814ed24618e
-- title:
--   $f^{\mu}_{\alpha,\gamma}(\mu,\mu)=\mu$ for all $\mu$ iff $2\alpha-\gamma=1$
-- statement:
--   **When does the generalized log-odds aggregator respect the prior?** Let $f^{\mu}_{\alpha,\gamma}$ be the generalized log-odds aggregation function of Definition 5.2,
--   $$\operatorname{logit}f^{\mu}_{\alpha,\gamma}(x_1,x_2)=\alpha\operatorname{logit}x_1+\alpha\operatorname{logit}x_2-\gamma\operatorname{logit}\mu .$$
--   If both experts' signals are uninformative, both report the prior mean $\mu$ and the omniscient forecast is $\mu$. At this profile,
--   $$\operatorname{logit}f^{\mu}_{\alpha,\gamma}(\mu,\mu)=(2\alpha-\gamma)\operatorname{logit}\mu .$$
--   Consequently:
--
--   1. $f^{\mu}_{\alpha,\gamma}(\mu,\mu)=\mu$ for every prior mean $\mu\in(0,1)$ **if and only if** $2\alpha-\gamma=1$;
--   2. for every $\mu\in(\tfrac12,1)$,
--   $$f^{\mu}_{\alpha,\gamma}(\mu,\mu)<\mu\iff2\alpha-\gamma<1,$$
--   so if $2\alpha-\gamma<1$ the aggregator pulls the prior toward $\tfrac12$ on uninformative profiles, and by symmetry pushes it up for $\mu<\tfrac12$.
--
--   For example, Kong et al.'s family (Eqn. (7)) corresponds to $\alpha=1$, $\gamma=2\hat\lambda-1$, so it is prior-consistent exactly at $\hat\lambda=1$, where it reduces to Bayes' rule for the states $\{0,1\}$.
--
--   **Formalization Note** `fAlphaGamma α γ μ` is the platform definition; real powers are `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Definition 5.2 (p. 22); Eqn. (7) (p. 13) for the Kong et al. family

import Mathlib
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg
theorem fAlphaGamma_prior_consistency (α γ : ℝ) :
    ((∀ μ ∈ Set.Ioo (0:ℝ) 1, fAlphaGamma α γ μ μ μ = μ) ↔ 2 * α - γ = 1) ∧
      (∀ μ : ℝ, 1 / 2 < μ → μ < 1 → (fAlphaGamma α γ μ μ μ < μ ↔ 2 * α - γ < 1))  := by sorry
end PriorAgnosticAgg
