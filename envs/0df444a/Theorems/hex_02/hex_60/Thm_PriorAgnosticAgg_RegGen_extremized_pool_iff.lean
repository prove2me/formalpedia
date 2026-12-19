-- Prove2me | Theorems.hex_02.hex_60.Thm_PriorAgnosticAgg_RegGen_extremized_pool_iff
-- name    : PriorAgnosticAgg.RegGen_extremized_pool_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:16:00.905005+00:00
-- url     : https://prove2.me/theorems/0260a0a2-9cf0-5898-aca9-5e7a163f1e01
-- title:
--   For $k\ge1/5$: $A^k/(A^k+(1-A)^k)$ is minimax iff $k\le2$
-- statement:
--   **Exact threshold for extremizing the average forecast.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For $k>0$ let $A=\tfrac{x_1+x_2}2$ and
--   $$t_k(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k},$$
--   the pool that multiplies the log-odds of the average forecast by $k$. For every $k\ge\tfrac15$,
--   $$R_{\mathrm{Gen}}(t_k)=\tfrac14\iff k\le2 .$$
--
--   Rescaling the log-odds of the average by any factor in $[\tfrac15,2]$, whether shrinking ($k<1$) or extremizing ($k>1$), is exactly as robust as the best possible aggregator. Doubling is the largest admissible factor: any stronger extremization strictly increases the worst-case regret.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; extremized linear pool as in Baron, Mellers, Tetlock, Stone, Ungar (2014), Two reasons to make aggregated probability forecasts more extreme, Decision Analysis 11(2)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_extremized_pool_iff :
    ∀ k : ℝ, 1/5 ≤ k →
      (RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) := by sorry
end PriorAgnosticAgg
