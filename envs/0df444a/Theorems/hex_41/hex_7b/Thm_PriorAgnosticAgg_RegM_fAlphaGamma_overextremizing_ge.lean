-- Prove2me | Theorems.hex_41.hex_7b.Thm_PriorAgnosticAgg_RegM_fAlphaGamma_overextremizing_ge
-- name    : PriorAgnosticAgg.RegM_fAlphaGamma_overextremizing_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:37:54.881394+00:00
-- url     : https://prove2.me/theorems/417b7aaa-dc9b-5462-ab40-555acca347ec
-- title:
--   Over-extremizing with known prior mean: $\inf_{\alpha\ge1,\gamma}R_{\mathrm M}(f_{\alpha,\gamma})\ge0.0357$
-- statement:
--   **When the prior mean is known, over-extremizing costs at least $0.0357$, for every prior weight $\gamma$.** Let $f_{\alpha,\gamma}$ be the aggregation function of Definition 5.2, which also sees the prior mean $\mu=\mathbb E[\theta]$:
--   $$\operatorname{logit} f_{\alpha,\gamma}(x_1,x_2;\mu)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)-\gamma\operatorname{logit}\mu .$$
--   Let $R_{\mathrm M}(f)$ be the worst-case expected squared regret over all conditionally independent instances (any prior, any two-point state space in $[0,1]$), where the aggregator receives the reports together with the prior mean (Section 5). Then
--   $$\inf_{\alpha\ge1}\ \inf_{\gamma\in\mathbb R}\ R_{\mathrm M}(f_{\alpha,\gamma})\ \ge\ \frac{357}{10000}=0.0357 .$$
--
--   Proposition 5.3's $f_{0.656089,\,0.498268}$ achieves $R_{\mathrm M}\le0.022763$, so every $\alpha\ge1$ is worse by more than $56\%$, whatever weight $\gamma$ is given to the prior mean. Together with the companion bound $\inf_{\alpha\le1/2}\inf_\gamma R_{\mathrm M}(f_{\alpha,\gamma})\ge0.0258$ for non-extremizing parameters, knowing the prior mean does not remove the need for moderate extremization, with $\alpha$ strictly inside $(\tfrac12,1)$.
--
--   **Formalization Note** `RegM F C` is the platform's worst-case regret of a marginal-dependent aggregator over instances in class `C`, valued in `EReal`. Here the aggregator reads the prior mean as the mean $\int x\,dP_1$ of expert 1's report distribution, which equals $\mathbb E[\theta]$.
-- source:
--   arXiv:2604.24517v2, Section 5, Definition 5.2 and Proposition 5.3 (known-marginal aggregation f_{α,γ})

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
universe u

namespace PriorAgnosticAgg
theorem RegM_fAlphaGamma_overextremizing_ge :
    (((357/10000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Ici (1:ℝ), ⨅ γ : ℝ, RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI := by sorry
end PriorAgnosticAgg
