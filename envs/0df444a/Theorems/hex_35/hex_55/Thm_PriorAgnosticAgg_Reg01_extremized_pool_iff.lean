-- Prove2me | Theorems.hex_35.hex_55.Thm_PriorAgnosticAgg_Reg01_extremized_pool_iff
-- name    : PriorAgnosticAgg.Reg01_extremized_pool_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:17:23.454047+00:00
-- url     : https://prove2.me/theorems/355520d9-3cf3-5b8e-82bf-241ebf13d1fd
-- title:
--   Known states $\{0,1\}$: for $k\ge1/5$, $A^k/(A^k+(1-A)^k)$ is minimax iff $k\le2$
-- statement:
--   **Known states $\{0,1\}$: exact threshold for extremizing the average.** Let $R_{\{0,1\}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all information structures whose two states are $\theta_1=0$ and $\theta_2=1$. For $k>0$ let $A=\tfrac{x_1+x_2}2$ and
--   $$t_k(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k}.$$
--   For every $k\ge\tfrac15$,
--   $$R_{\{0,1\}}(t_k)=\tfrac14\iff k\le2 .$$
--
--   So the threshold $k=2$ for general information structures persists when the states are known to be $\{0,1\}$. The witnesses of failure for $k>2$ already have states $\{0,1\}$.
-- source:
--   arXiv:2604.24517v2, Section 4 (known binary state space {0,1}, Arieli et al. 2018 benchmark) and Corollary 4.2 (p. 18-19); extremized linear pool as in Baron, Mellers, Tetlock, Stone, Ungar (2014), Decision Analysis 11(2)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg01_extremized_pool_iff :
    ∀ k : ℝ, 1/5 ≤ k →
      (Reg.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) := by sorry
end PriorAgnosticAgg
