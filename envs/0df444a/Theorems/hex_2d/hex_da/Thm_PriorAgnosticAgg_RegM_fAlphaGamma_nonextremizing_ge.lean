-- Prove2me | Theorems.hex_2d.hex_da.Thm_PriorAgnosticAgg_RegM_fAlphaGamma_nonextremizing_ge
-- name    : PriorAgnosticAgg.RegM_fAlphaGamma_nonextremizing_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:28:18.229864+00:00
-- url     : https://prove2.me/theorems/2dda248e-9b13-52bc-a892-4d39eddcb649
-- title:
--   Known marginals, non-extremizing: $\inf_{\alpha\le1/2,\gamma}R^{\mathrm M}_{\mathrm{CI}}(f_{\alpha,\gamma})\ge0.0258$
-- statement:
--   **Known marginals: extremizing is necessary, whatever the prior correction.** Let $f^{\mu}_{\alpha,\gamma}$ be the generalized log-odds aggregation function of Definition 5.2,
--   $$\operatorname{logit} f^{\mu}_{\alpha,\gamma}(x_1,x_2)=\alpha\bigl(\operatorname{logit}x_1+\operatorname{logit}x_2\bigr)-\gamma\operatorname{logit}\mu ,$$
--   with $\mu$ the prior mean read off from the experts' marginal report distributions. Let $R^{\mathrm M}_{\mathrm{CI}}$ be the worst-case expected squared regret of a marginal-aware aggregator over all conditionally independent information structures with unknown state space (Section 5). If the report weight satisfies $\alpha\le\tfrac12$, so that the aggregator does not extremize the experts' combined evidence, then no prior correction helps:
--   $$\inf_{\alpha\le1/2}\ \inf_{\gamma\in\mathbb R}R^{\mathrm M}_{\mathrm{CI}}\bigl(f_{\alpha,\gamma}\bigr)\ \ge\ \frac{258}{10000}=0.0258 .$$
--
--   Proposition 5.3 uses the extremizing weight $\alpha=0.656089$ and achieves $\approx0.022763$. By this theorem, every non-extremizing member of the family is worse by at least $3\cdot10^{-3}$. Together with the analogous results for $f_\alpha$ in the unknown-state and known-state settings, extremization is essential in all three benchmarks of the paper.
--
--   **Formalization Note** `RegM g C` is the platform's worst-case regret of a marginal-aware aggregator over the class `C`, valued in `EReal`; the aggregator receives expert 1's marginal `P₁` and uses its mean as $\mu$.
-- source:
--   arXiv:2604.24517v2, Definition 5.2 and Proposition 5.3 (known-marginal setting, Section 5.1)

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
universe u

namespace PriorAgnosticAgg
theorem RegM_fAlphaGamma_nonextremizing_ge :
    (((258/10000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Iic (1/2:ℝ), ⨅ γ : ℝ, RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI := by sorry
end PriorAgnosticAgg
