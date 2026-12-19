-- Prove2me | Theorems.hex_0b.hex_1e.Thm_PriorAgnosticAgg_RegGen_fAlpha_mid_eq
-- name    : PriorAgnosticAgg.RegGen_fAlpha_mid_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:34:33.428617+00:00
-- url     : https://prove2.me/theorems/0b1e9d8d-20a6-5e8f-84c4-832736e72078
-- title:
--   $R_{\mathrm{Gen}}(f_\alpha)=1/4$ for $\tfrac12\le\alpha\le1$
-- statement:
--   **Every log-odds aggregator with $\tfrac12\le\alpha\le1$ is minimax-optimal on general information structures.** For $\alpha\ge0$ let $f_\alpha$ be the log-odds aggregation function of Definition 3.1,
--   $$\operatorname{logit}f_\alpha(x_1,x_2)=\alpha\bigl(\operatorname{logit}x_1+\operatorname{logit}x_2\bigr),$$
--   with the boundary convention of the definition. Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient forecast $\mathbb E[\theta\mid s_1,s_2]$. The supremum is over all binary state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$, all priors and all information structures, with no conditional-independence assumption (Section 4.2). Then for every $\alpha\in[\tfrac12,1]$,
--   $$R_{\mathrm{Gen}}(f_\alpha)=\frac14 .$$
--
--   By Corollary 4.2, $\tfrac14$ is the minimax value over general structures, so each such $f_\alpha$ is minimax-optimal there. In particular this holds for the paper's $\alpha=0.585$ aggregator, which is near-optimal for conditionally independent structures (Theorem 3.2).
--
--   **Formalization Note** `RegGen f` is the platform's worst-case regret over all instances, valued in `EReal`; `fAlpha α` uses the real power `((1-x)/x)^α`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (log-odds aggregation function f_alpha), Section 4.2 and Corollary 4.2 (general information structures: inf_f Reg = 1/4), Lemma 2.1 (regret = E[(f - p12)^2])

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlpha_mid_eq (α : ℝ) (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    RegGen.{u} (fAlpha α) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
