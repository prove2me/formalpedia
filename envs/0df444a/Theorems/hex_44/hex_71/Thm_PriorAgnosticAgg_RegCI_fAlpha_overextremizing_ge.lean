-- Prove2me | Theorems.hex_44.hex_71.Thm_PriorAgnosticAgg_RegCI_fAlpha_overextremizing_ge
-- name    : PriorAgnosticAgg.RegCI_fAlpha_overextremizing_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:30:12.930481+00:00
-- url     : https://prove2.me/theorems/4471cd44-b10b-50f8-a6c8-f64f77229eb4
-- title:
--   Naive Bayes or beyond: $\inf_{\alpha\ge1}R_{\mathrm{CI}}(f_\alpha)\ge0.04179$
-- statement:
--   **Naive Bayes and more aggressive extremization cost at least $0.0418$ in the unknown-state setting.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$. The case $\alpha=1$ is the naive-Bayes rule that adds the experts' log-odds, which is exactly Bayesian when the prior is $\tfrac12$ and the experts are conditionally independent. Larger $\alpha$ extremizes even more. Let $R_{\mathrm{CI}}(f)$ be the worst-case expected squared regret over all priors, all state spaces $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$ and all conditionally independent information structures (Section 2). Then
--   $$\inf_{\alpha\ge1}R_{\mathrm{CI}}(f_\alpha)\ \ge\ \frac{4179}{100000}=0.04179 .$$
--
--   Theorem 3.2's $f_{0.585}$ achieves $R_{\mathrm{CI}}\le0.025512$. By this theorem, every $\alpha\ge1$ is worse by at least $1.6\cdot10^{-2}$, about 64%. Together with the bound $\inf_{\alpha\le1/2}R_{\mathrm{CI}}(f_\alpha)\ge0.0295$ for non-extremizing parameters, the good parameters lie strictly inside $(\tfrac12,1)$: the aggregator must extremize, but much less than naive Bayes.
--
--   **Formalization Note** `RegCI f` is the platform's worst-case regret over conditionally independent instances, valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Theorem 3.2, Figure 1 (α = 1 is naive Bayes / summing log-odds)

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegCI_fAlpha_overextremizing_ge :
    (((4179/100000 : ℝ)) : EReal) ≤ ⨅ α ∈ Set.Ici (1:ℝ), RegCI.{u} (fAlpha α) := by sorry
end PriorAgnosticAgg
