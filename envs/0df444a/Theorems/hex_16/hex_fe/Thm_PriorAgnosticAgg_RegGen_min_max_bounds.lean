-- Prove2me | Theorems.hex_16.hex_fe.Thm_PriorAgnosticAgg_RegGen_min_max_bounds
-- name    : PriorAgnosticAgg.RegGen_min_max_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:19:19.105844+00:00
-- url     : https://prove2.me/theorems/16fea57b-a60e-5cec-8df9-df1cdb9c1c92
-- title:
--   $\min,\max$: $77/256\le R_{\mathrm{Gen}}\le151/500$
-- statement:
--   **Worst-case regret of the minimum and the maximum on general structures.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case regret of an aggregation function over all binary-state information structures (Section 4.2 of the source), whose minimax value is $\tfrac14$ (Corollary 4.2). The two order-statistic aggregators $\min(x_1,x_2)$ and $\max(x_1,x_2)$ satisfy
--   $$\frac{77}{256}\ \le\ R_{\mathrm{Gen}}(\min)\ \le\ \frac{151}{500},\qquad \frac{77}{256}\ \le\ R_{\mathrm{Gen}}(\max)\ \le\ \frac{151}{500}.$$
--
--   So both $R_{\mathrm{Gen}}(\min)$ and $R_{\mathrm{Gen}}(\max)$ lie in $[0.30078,\,0.302]$, about $20\%$ above the minimax value $\tfrac14$. Numerically the exact value is $0.30097\ldots$. The two extreme power means ($p=\mp\infty$) therefore lie strictly outside the minimax window $-2\le p\le4$ of the power means, and the gap is pinned to within $1.3\times10^{-3}$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_min_max_bounds :
    (((77 / 256 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ∧
      RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ≤ ((151 / 500 : ℝ) : EReal)) ∧
    (((77 / 256 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ => max x₁ x₂) ∧
      RegGen.{u} (fun x₁ x₂ => max x₁ x₂) ≤ ((151 / 500 : ℝ) : EReal)) := by sorry
end PriorAgnosticAgg
