-- Prove2me | Theorems.hex_14.hex_19.Thm_PriorAgnosticAgg_Reg01_fAlpha_eq_quarter_iff
-- name    : PriorAgnosticAgg.Reg01_fAlpha_eq_quarter_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:02:43.950325+00:00
-- url     : https://prove2.me/theorems/14199150-1698-54ff-9570-38586ebe4c33
-- title:
--   Log-odds $f_\alpha$, states $\{0,1\}$: $\mathrm{Reg}=1/4$ iff $\alpha\le1$
-- statement:
--   **Log-odds aggregation with known states $\{0,1\}$: exact minimax range.** Fix the state space to $\Theta=\{0,1\}$ and allow arbitrary (possibly correlated) information structures. Let $\mathrm{Reg}_{\{0,1\}}(f)$ be the worst-case regret of an aggregation function $f$ over this class. Every $f$ has $\mathrm{Reg}_{\{0,1\}}(f)\ge\tfrac14$: the Arieli et al. instance in the proof of Corollary 4.2 uses $\Theta=\{0,1\}$.
--
--   For $\alpha\ge0$, let $f_\alpha$ be the log-odds aggregator of Definition 3.1:
--   $$f_\alpha(x_1,x_2)=\frac{1}{1+\bigl(\tfrac{1-x_1}{x_1}\bigr)^{\alpha}\bigl(\tfrac{1-x_2}{x_2}\bigr)^{\alpha}} .$$
--   Then
--   $$\mathrm{Reg}_{\{0,1\}}(f_\alpha)=\tfrac14\iff \alpha\le 1 .$$
--
--   So the paper's robust choices $\alpha=0.585$ (Theorem 3.2) and $\alpha=0.5168$ (Proposition 3.5) also stay minimax-optimal when the conditional-independence assumption is dropped, even with known states. The naive-Bayes aggregator $\alpha=1$ is the extreme case, and every $\alpha>1$ is strictly worse than the constant forecast $\tfrac12$.
--
--   **Formalization Note.** $\mathrm{Reg}_{\{0,1\}}$ is `Reg f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)`. The boundary convention of `fAlpha` is the extended log-odds one.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (p. 8, log-odds aggregation function f_alpha) and Corollary 4.2 (p. 18-19, general structures, minimax 1/4, lower bound with Theta = {0,1})

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
universe u

namespace PriorAgnosticAgg
theorem Reg01_fAlpha_eq_quarter_iff (α : ℝ) (hα : 0 ≤ α) :
    Reg.{u} (fAlpha α) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 1 := by sorry
end PriorAgnosticAgg
