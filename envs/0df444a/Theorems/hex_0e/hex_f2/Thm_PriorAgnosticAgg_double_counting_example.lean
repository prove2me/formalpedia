-- Prove2me | Theorems.hex_0e.hex_f2.Thm_PriorAgnosticAgg_double_counting_example
-- name    : PriorAgnosticAgg.double_counting_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:24:35.901494+00:00
-- url     : https://prove2.me/theorems/0ef23d8f-2dcf-579e-b525-cfb554e201a4
-- title:
--   Naive log-odds summation double-counts the prior (footnote 3 example)
-- statement:
--   Take states $\{0,1\}$ with prior mean $\mu=0.8$, so the prior odds are $4$. Suppose both experts report $x_1=x_2=\tfrac89$, which is odds $8$ each.
--
--   Naive log-odds summation is $f_1$, with $\operatorname{logit} f_1=\operatorname{logit}x_1+\operatorname{logit}x_2$. It multiplies the odds to $64$, giving
--   $$f_1\big(\tfrac89,\tfrac89\big)=\frac{64}{65}\approx0.985 .$$
--
--   The correct Bayesian update under conditional independence removes the prior once, $\operatorname{logit}f^{\mathrm{Bayes}}=\operatorname{logit}x_1+\operatorname{logit}x_2-\operatorname{logit}\mu$. This is the generalized aggregator $f_{1,1}$ with prior mean $\mu=\tfrac45$. The resulting odds are $64/4=16$, so
--   $$f_{1,1}\big(\tfrac89,\tfrac89\big)=\frac{16}{17}\approx0.941 .$$
--
--   This numerical example in footnote 3 shows how summing log-odds without subtracting the prior counts the prior twice. That is the motivation for shrinking the weight $\alpha$ below $1$.
-- source:
--   arXiv:2604.24517v2, footnote 3, p. 9 (numerical example: mu = 0.8, x1 = x2 = 8/9, odds 64 vs 16)

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg
theorem double_counting_example :
    fAlpha 1 (8/9) (8/9) = 64/65 ∧ fAlphaGamma 1 1 (4/5) (8/9) (8/9) = 16/17 := by sorry
end PriorAgnosticAgg
