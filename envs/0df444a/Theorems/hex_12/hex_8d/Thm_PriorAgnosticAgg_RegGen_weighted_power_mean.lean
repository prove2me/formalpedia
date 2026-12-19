-- Prove2me | Theorems.hex_12.hex_8d.Thm_PriorAgnosticAgg_RegGen_weighted_power_mean
-- name    : PriorAgnosticAgg.RegGen_weighted_power_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:43:31.015667+00:00
-- url     : https://prove2.me/theorems/128d09ba-de8d-5ecf-915f-742c6b786b8f
-- title:
--   Weighted power means $M_{p,w}$, $1\le p\le4$, are general-minimax
-- statement:
--   **Weighted power means are general-minimax for $1\le p\le4$.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For every weight $w\in[0,1]$ and every exponent $1\le p\le4$, the weighted power mean
--   $$M_{p,w}(x_1,x_2)=\bigl(w\,x_1^p+(1-w)\,x_2^p\bigr)^{1/p}$$
--   satisfies
--   $$R_{\mathrm{Gen}}(M_{p,w})=\tfrac14 .$$
--
--   The case $w=\tfrac12$ recovers the symmetric power means on $[1,4]$. The general case shows that minimax optimality survives giving the two experts unequal weights, uniformly in the weight.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_weighted_power_mean (w p : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hp1 : 1 ≤ p) (hp4 : p ≤ 4) :
    RegGen.{u} (fun x₁ x₂ => (w * x₁ ^ p + (1 - w) * x₂ ^ p) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
