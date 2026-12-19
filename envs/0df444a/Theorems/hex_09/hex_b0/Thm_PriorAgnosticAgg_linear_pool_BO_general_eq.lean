-- Prove2me | Theorems.hex_09.hex_b0.Thm_PriorAgnosticAgg_linear_pool_BO_general_eq
-- name    : PriorAgnosticAgg.linear_pool_BO_general_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:12:14.424408+00:00
-- url     : https://prove2.me/theorems/09b0ef7b-7ab6-5a31-99c5-ba962f16f9d5
-- title:
--   Linear pools: $R_{\mathrm{BO}}=\max(w,1-w)^2/4$, $R_{\mathrm{Gen}}=1/4$
-- statement:
--   **Linear opinion pools on Blackwell-ordered and general information structures.** For a weight $w\in[0,1]$ let $f_w(x_1,x_2)=w\,x_1+(1-w)\,x_2$ be the linear pool of the two experts' forecasts. Let $R_{\mathrm{BO}}(f)$, $R_{\mathrm{CI}\cap\mathrm{BO}}(f)$ and $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast $\mathbb E[\theta\mid s_1,s_2]$. The supremum runs over all state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$, all priors, and respectively
--
--   1. all Blackwell-ordered information structures, in which one of the experts, either one, is sufficient for the pair of signals (Section 4.1);
--   2. those that are moreover conditionally independent;
--   3. all information structures (Section 4.2).
--
--   Then
--   $$R_{\mathrm{BO}}(f_w)=R_{\mathrm{CI}\cap\mathrm{BO}}(f_w)=\frac{\max(w,1-w)^2}{4},\qquad R_{\mathrm{Gen}}(f_w)=\frac14 .$$
--
--   So every linear pool, simple averaging included, attains the general minimax value $\tfrac14$ of Corollary 4.2. On Blackwell-ordered structures, however, even the best pool ($w=\tfrac12$, regret $\tfrac1{16}$) is far from the minimax value $\tfrac{5\sqrt5-11}{8}\approx0.0225$ of Corollary 4.1. Together with the conditionally independent case, the worst-case regret of a linear pool is the same, $\max(w,1-w)^2/4$, on the conditionally independent, Blackwell-ordered and combined classes.
--
--   **Formalization Note** `RegBO`, `Reg f (fun I => I.IsCI ∧ I.IsBlackwellOrdered)` and `RegGen` are the platform's worst-case regrets over the respective classes, valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Section 4 (Blackwell-ordered and general information structures: Corollary 4.1, Corollary 4.2, Eq. (8)) and Tables 2/4 (Simple Averaging baseline)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem linear_pool_BO_general_eq (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    RegBO.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) = ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) ∧
    Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) (fun I => I.IsCI ∧ I.IsBlackwellOrdered)
      = ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
