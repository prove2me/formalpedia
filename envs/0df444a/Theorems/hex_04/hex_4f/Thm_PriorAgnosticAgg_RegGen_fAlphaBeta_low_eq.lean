-- Prove2me | Theorems.hex_04.hex_4f.Thm_PriorAgnosticAgg_RegGen_fAlphaBeta_low_eq
-- name    : PriorAgnosticAgg.RegGen_fAlphaBeta_low_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:56:48.998306+00:00
-- url     : https://prove2.me/theorems/044f114c-0cd3-5ad7-910e-7d987b5c1509
-- title:
--   Weighted log-odds pooling with $\alpha+\beta\le1$ is minimax
-- statement:
--   **Weighted log-odds pooling with total weight at most one is minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with two experts (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). The weighted log-odds aggregator $f_{\alpha,\beta}$ is defined by
--   $$\operatorname{logit}f_{\alpha,\beta}(x_1,x_2)=\alpha\operatorname{logit}x_1+\beta\operatorname{logit}x_2 ,$$
--   with the boundary convention of Definition 3.1. The symmetric case $\alpha=\beta$ is the paper's $f_\alpha$.
--
--   If $\alpha,\beta\ge0$ and $\alpha+\beta\le1$, then
--   $$R_{\mathrm{Gen}}(f_{\alpha,\beta})=\tfrac14 .$$
--
--   This includes weighted geometric pooling of the odds ($\alpha+\beta=1$) for every choice of weights. For $\alpha=\beta$ it recovers the minimaxity of $f_\alpha$ for $\alpha\le\tfrac12$.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (p. 8) and Section 4.2, Corollary 4.2 (p. 18-19): log-odds aggregation, general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_99.hex_c5.Def_PriorAgnosticAgg_fAlphaBeta
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlphaBeta_low_eq (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) (h1 : α + β ≤ 1) :
    RegGen.{u} (fAlphaBeta α β) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
