-- Prove2me | Theorems.hex_36.hex_65.Thm_PriorAgnosticAgg_RegGen_extremized_pool_classification
-- name    : PriorAgnosticAgg.RegGen_extremized_pool_classification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:52:13.546325+00:00
-- url     : https://prove2.me/theorems/366553f7-9102-5ebf-b126-fb3ad3bc5517
-- title:
--   Extremized pools: minimax for $k\in[3/5,8/5]\cup\{2\}$, not minimax for any $k>2$
-- statement:
--   **Which extremizations of the average are minimax?** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For $k>0$, let $A=\tfrac{x_1+x_2}2$ and
--   $$t_k(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k},$$
--   the pool that multiplies the log-odds of the average forecast by $k$. Then:
--
--   1. $R_{\mathrm{Gen}}(t_k)=\tfrac14$ for every $k\in[\tfrac35,\tfrac85]$ and for $k=2$;
--   2. $R_{\mathrm{Gen}}(t_k)>\tfrac14$ for every $k>2$.
--
--   So $k=2$ is the largest minimax exponent: doubling the log-odds of the average is the strongest extremization that keeps prior-agnostic optimality, and any stronger one loses it.
--
--   **Formalization Note** The exponent is a real number and the powers are `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4, diagonal lower bound; extremized linear pool as in Baron, Mellers, Tetlock, Stone, Ungar (2014), Two reasons to make aggregated probability forecasts more extreme, Decision Analysis 11(2)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_extremized_pool_classification :
    (∀ k : ℝ, (3/5 ≤ k ∧ k ≤ 8/5) ∨ k = 2 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ k : ℝ, 2 < k →
      ((1 / 4 : ℝ) : EReal) <
        RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))) := by sorry
end PriorAgnosticAgg
