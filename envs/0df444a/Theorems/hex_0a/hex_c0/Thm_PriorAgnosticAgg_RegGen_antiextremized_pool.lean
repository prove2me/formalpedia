-- Prove2me | Theorems.hex_0a.hex_c0.Thm_PriorAgnosticAgg_RegGen_antiextremized_pool
-- name    : PriorAgnosticAgg.RegGen_antiextremized_pool
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:45:04.550712+00:00
-- url     : https://prove2.me/theorems/0ac03a25-60ee-5400-a7cc-46477a52653c
-- title:
--   Anti-extremized linear pool $A^k/(A^k+(1-A)^k)$ is minimax for $k\in[3/5,1]$
-- statement:
--   **Anti-extremized linear pools.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2).
--
--   For $k>0$, let $A=\tfrac{x_1+x_2}2$ and
--   $$t_k(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k},$$
--   which multiplies the log-odds of the average forecast by $k$. For every exponent $k\in[\tfrac35,1]$,
--   $$R_{\mathrm{Gen}}(t_k)=\tfrac14 .$$
--
--   Here $k<1$ pulls the average *towards* $\tfrac12$ (anti-extremization, or shrinkage). Together with the companion result for $k\in[1,\tfrac85]$, every log-odds rescaling of the average with factor $k\in[\tfrac35,\tfrac85]$ is exactly minimax. Moderate shrinkage and moderate extremization therefore both cost nothing in prior-agnostic robustness.
--
--   **Formalization Note** The exponent is a real number and the powers are `Real.rpow`. The aggregator is written inline as a function of $(x_1,x_2)$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; extremized linear pool as in Baron, Mellers, Tetlock, Stone, Ungar (2014), Two reasons to make aggregated probability forecasts more extreme, Decision Analysis 11(2)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_antiextremized_pool :
    ∀ k : ℝ, 3/5 ≤ k → k ≤ 1 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
