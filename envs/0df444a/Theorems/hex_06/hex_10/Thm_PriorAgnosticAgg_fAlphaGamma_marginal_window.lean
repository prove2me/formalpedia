-- Prove2me | Theorems.hex_06.hex_10.Thm_PriorAgnosticAgg_fAlphaGamma_marginal_window
-- name    : PriorAgnosticAgg.fAlphaGamma_marginal_window
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:00:51.564147+00:00
-- url     : https://prove2.me/theorems/0610d8f9-a971-5803-9cb6-e463b7f6f1ab
-- title:
--   Proposition 5.3's evidence weight is forced: $R_{\mathrm M}(f_{\alpha,\gamma})\le0.022763\Rightarrow\alpha\in[0.65,0.66]$
-- statement:
--   **The evidence weight in Proposition 5.3 is essentially forced, whatever the prior weight.** Let $f_{\alpha,\gamma}$ be the aggregation function of Definition 5.2, which also receives the prior mean $\mu$:
--   $$\operatorname{logit} f_{\alpha,\gamma}(x_1,x_2;\mu)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)-\gamma\operatorname{logit}\mu .$$
--   Let $R_{\mathrm M}(f)$ be its worst-case expected squared regret over all conditionally independent instances (any prior, any two-point state space in $[0,1]$), the aggregator being fed the prior mean (Section 5). For all real $\alpha$ and $\gamma$,
--   $$R_{\mathrm M}(f_{\alpha,\gamma})\le0.022763\quad\Longrightarrow\quad\frac{13}{20}\le\alpha\le\frac{33}{50},\qquad\text{i.e. }\alpha\in[0.65,\,0.66].$$
--
--   Proposition 5.3 reports that $(\alpha,\gamma)\approx(0.656089,0.498268)$ achieves $R_{\mathrm M}\approx0.022763$. This theorem shows that the evidence weight $\alpha$ of any pair matching that guarantee lies within $0.01$ of the paper's value, no matter how the prior weight $\gamma$ is chosen. Equivalently, if $\alpha\notin[0.65,0.66]$, then $R_{\mathrm M}(f_{\alpha,\gamma})\ge0.0227631$ for every $\gamma$.
--
--   **Formalization Note** `RegM F C` is the platform's worst-case regret of a marginal-dependent aggregator over instances in class `C`, valued in `EReal`. The aggregator reads the prior mean as the mean $\int x\,dP_1$ of expert 1's report distribution, which equals $\mathbb E[\theta]$.
-- source:
--   arXiv:2604.24517v2, Section 5, Definition 5.2 and Proposition 5.3 ((α,γ) ≈ (0.656089, 0.498268), regret ≈ 0.022763); Table 6

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
universe u

namespace PriorAgnosticAgg
theorem fAlphaGamma_marginal_window (α γ : ℝ)
    (h : RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI ≤ (((22763/1000000 : ℝ)) : EReal)) :
    (13/20:ℝ) ≤ α ∧ α ≤ (33/50:ℝ) := by sorry
end PriorAgnosticAgg
