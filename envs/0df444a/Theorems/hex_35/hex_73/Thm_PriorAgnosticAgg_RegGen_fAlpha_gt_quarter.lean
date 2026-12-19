-- Prove2me | Theorems.hex_35.hex_73.Thm_PriorAgnosticAgg_RegGen_fAlpha_gt_quarter
-- name    : PriorAgnosticAgg.RegGen_fAlpha_gt_quarter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:26:10.748587+00:00
-- url     : https://prove2.me/theorems/3573c8b9-bb87-515f-aa1c-e40397b67488
-- title:
--   $f_\alpha$ with $\alpha>1$: $R_{\mathrm{Gen}}(f_\alpha)>1/4$
-- statement:
--   **Log-odds aggregators with $\alpha>1$ are not minimax-optimal on general structures.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1,
--   $$\operatorname{logit} f_\alpha(x_1,x_2)=\alpha\bigl(\operatorname{logit}x_1+\operatorname{logit}x_2\bigr),$$
--   now with any real $\alpha>1$. Let $R^{\{0,1\}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast over all information structures on $\Theta=\{0,1\}$, and let $R_{\mathrm{Gen}}(f)$ be the same over all state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$. Then for every $\alpha>1$
--   $$R^{\{0,1\}}(f_\alpha)>\frac14\qquad\text{and}\qquad R_{\mathrm{Gen}}(f_\alpha)>\frac14 .$$
--
--   Definition 3.1 restricts $\alpha$ to $[0,1]$. This theorem shows the restriction is necessary for optimality on general structures, where the minimax value is $\tfrac14$ (Corollary 4.2). By contrast, $R_{\mathrm{Gen}}(f_\alpha)=\tfrac14$ is proved on the platform for $\alpha\in\{\tfrac14,\tfrac12,\tfrac34\}$, and holds numerically for all $\alpha\le1$. Numerically the excess grows quickly: about $0.2565$ at $\alpha=1.2$ and $0.33$ at $\alpha=2$.
--
--   **Formalization Note** `fAlpha α` uses real powers of the odds and the platform's boundary convention; the suprema are valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (log-odds aggregation, alpha in [0,1]) and Corollary 4.2 (general minimax value 1/4)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlpha_gt_quarter (α : ℝ) (hα : 1 < α) :
    ((1 / 4 : ℝ) : EReal) < Reg.{u} (fAlpha α) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fAlpha α) := by sorry
end PriorAgnosticAgg
