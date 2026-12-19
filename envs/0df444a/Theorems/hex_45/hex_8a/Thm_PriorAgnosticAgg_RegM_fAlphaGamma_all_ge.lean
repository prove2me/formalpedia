-- Prove2me | Theorems.hex_45.hex_8a.Thm_PriorAgnosticAgg_RegM_fAlphaGamma_all_ge
-- name    : PriorAgnosticAgg.RegM_fAlphaGamma_all_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:36:03.425045+00:00
-- url     : https://prove2.me/theorems/458a5365-8e01-5eeb-abff-f88ec094286b
-- title:
--   $\inf_{\alpha,\gamma\in\mathbb R}R^{\mathrm M}_{\mathrm{CI}}(f_{\alpha,\gamma})\ge0.02276$
-- statement:
--   **No generalized log-odds aggregator, for any real parameters, beats $0.02276$.** Let $f^{\mu}_{\alpha,\gamma}$ be the generalized log-odds aggregation function of Definition 5.2, which uses the prior mean $\mu$ inferred from the experts' marginal report distributions:
--   $$\operatorname{logit} f^{\mu}_{\alpha,\gamma}(x_1,x_2)=\alpha\bigl(\operatorname{logit}x_1+\operatorname{logit}x_2\bigr)+\gamma\operatorname{logit}\mu .$$
--   Let $R^{\mathrm{M}}_{\mathrm{CI}}(g)$ be the worst-case expected squared regret of a marginal-aware aggregator $g$ over all conditionally independent information structures with unknown state space (Section 5). Then
--   $$\inf_{\alpha\in\mathbb R}\ \inf_{\gamma\in\mathbb R}R^{\mathrm{M}}_{\mathrm{CI}}\bigl(f_{\alpha,\gamma}\bigr)\ \ge\ \frac{2276}{100000}=0.02276 .$$
--
--   Definition 5.2 restricts to $\alpha\in[0,1]$ and $\gamma\in[-1,1]$. This result shows that no choice of real parameters can do better than $0.02276$. Combined with Proposition 5.3's $(\alpha,\gamma)=(0.656089,0.498268)$ achieving $\approx0.022763$, the paper's parameters are optimal over all of $\mathbb R^2$ up to the paper's numerics.
--
--   **Formalization Note** `RegM g C` is the platform's worst-case regret of a marginal-aware aggregator over the class `C`, valued in `EReal`; the aggregator receives the expert-1 marginal `P₁` and uses its mean as $\mu$.
-- source:
--   arXiv:2604.24517v2, Definition 5.2, Proposition 5.3 and the worst-case configuration reported in its proof (Section 5.1)

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
universe u

namespace PriorAgnosticAgg
theorem RegM_fAlphaGamma_all_ge :
    (((2276/100000 : ℝ)) : EReal) ≤
      ⨅ α : ℝ, ⨅ γ : ℝ,
        RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI := by sorry
end PriorAgnosticAgg
