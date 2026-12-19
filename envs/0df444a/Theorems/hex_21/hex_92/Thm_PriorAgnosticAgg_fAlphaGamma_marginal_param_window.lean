-- Prove2me | Theorems.hex_21.hex_92.Thm_PriorAgnosticAgg_fAlphaGamma_marginal_param_window
-- name    : PriorAgnosticAgg.fAlphaGamma_marginal_param_window
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:15:13.493068+00:00
-- url     : https://prove2.me/theorems/219257ff-f01a-54e5-8fa3-048a68fe9a9f
-- title:
--   Proposition 5.3's parameters are forced: $R_{\mathrm M}(f_{\alpha,\gamma})\le0.022763\Rightarrow(\alpha,\gamma)\in[0.65,0.66]\times[0.45,0.55]$
-- statement:
--   **Both parameters in Proposition 5.3 are essentially forced.** Let $f_{\alpha,\gamma}$ be the aggregation function of Definition 5.2, which also receives the prior mean $\mu$:
--   $$\operatorname{logit} f_{\alpha,\gamma}(x_1,x_2;\mu)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)-\gamma\operatorname{logit}\mu .$$
--   Let $R_{\mathrm M}(f)$ be its worst-case expected squared regret over all conditionally independent instances (any prior, any two-point state space in $[0,1]$), the aggregator being fed the prior mean (Section 5). For all real $\alpha,\gamma$,
--   $$R_{\mathrm M}(f_{\alpha,\gamma})\le0.022763\quad\Longrightarrow\quad \alpha\in\Bigl[\frac{13}{20},\frac{33}{50}\Bigr]\ \text{ and }\ \gamma\in\Bigl[\frac{9}{20},\frac{11}{20}\Bigr].$$
--
--   Proposition 5.3 reports $(\alpha,\gamma)\approx(0.656089,0.498268)$ with $R_{\mathrm M}\approx0.022763$. Any pair matching this guarantee therefore lies in the box $[0.65,0.66]\times[0.45,0.55]$ around the paper's choice. In particular the prior weight $\gamma$ is forced to be close to $\tfrac12$. It is neither $0$ (ignoring the prior mean) nor $2\alpha-1\approx0.31$ (the prior-consistent choice).
--
--   **Formalization Note** `RegM F C` is the platform's worst-case regret of a marginal-dependent aggregator over instances in class `C`, valued in `EReal`. The aggregator reads the prior mean as the mean $\int x\,dP_1$ of expert 1's report distribution, which equals $\mathbb E[\theta]$.
-- source:
--   arXiv:2604.24517v2, Section 5, Definition 5.2 and Proposition 5.3 ((α,γ) ≈ (0.656089, 0.498268), regret ≈ 0.022763); Table 6

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
universe u

namespace PriorAgnosticAgg
theorem fAlphaGamma_marginal_param_window (α γ : ℝ)
    (h : RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI ≤ (((22763/1000000 : ℝ)) : EReal)) :
    ((13/20:ℝ) ≤ α ∧ α ≤ (33/50:ℝ)) ∧ ((9/20:ℝ) ≤ γ ∧ γ ≤ (11/20:ℝ)) := by sorry
end PriorAgnosticAgg
