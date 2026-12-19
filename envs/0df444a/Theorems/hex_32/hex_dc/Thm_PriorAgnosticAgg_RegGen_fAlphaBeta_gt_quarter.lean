-- Prove2me | Theorems.hex_32.hex_dc.Thm_PriorAgnosticAgg_RegGen_fAlphaBeta_gt_quarter
-- name    : PriorAgnosticAgg.RegGen_fAlphaBeta_gt_quarter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:56:48.40912+00:00
-- url     : https://prove2.me/theorems/32dc3b2b-b667-5766-8cd2-400bb3c53914
-- title:
--   Weighted log-odds pooling with $\alpha+\beta>2$ is not minimax
-- statement:
--   **Weighted log-odds pooling with total weight above two is not minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with two experts (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). The weighted log-odds aggregator $f_{\alpha,\beta}$ is defined by
--   $$\operatorname{logit}f_{\alpha,\beta}(x_1,x_2)=\alpha\operatorname{logit}x_1+\beta\operatorname{logit}x_2 ,$$
--   with the boundary convention of Definition 3.1. The symmetric case $\alpha=\beta$ is the paper's $f_\alpha$.
--
--   If $\alpha+\beta>2$, then
--   $$R_{01}(f_{\alpha,\beta})>\tfrac14\qquad\text{and}\qquad R_{\mathrm{Gen}}(f_{\alpha,\beta})>\tfrac14 ,$$
--   where $R_{01}$ is the worst-case regret in the two-expert model of Section 3 (binary state revealed by the joint information).
--
--   The total weight $\alpha+\beta$ measures how strongly the aggregate extremizes when the experts agree. Once it exceeds $2$, no choice of the split between the two experts keeps the aggregator minimax.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (p. 8) and Section 4.2, Corollary 4.2 (p. 18-19): log-odds aggregation, general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_99.hex_c5.Def_PriorAgnosticAgg_fAlphaBeta
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlphaBeta_gt_quarter (α β : ℝ) (h : 2 < α + β) :
    ((1 / 4 : ℝ) : EReal) < Reg.{u} (fAlphaBeta α β) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fAlphaBeta α β) := by sorry
end PriorAgnosticAgg
