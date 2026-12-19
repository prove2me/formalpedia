-- Prove2me | Theorems.hex_37.hex_b8.Thm_PriorAgnosticAgg_RegGen_single_report_band
-- name    : PriorAgnosticAgg.RegGen_single_report_band
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:39:40.30793+00:00
-- url     : https://prove2.me/theorems/37b8bf79-fe5f-5b5e-bf21-26f95d5106c0
-- title:
--   Single-expert aggregators: the diagonal band suffices
-- statement:
--   **Aggregators that follow a single expert.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with two experts (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Every minimax $f$ satisfies the diagonal band $\bigl(f(x,x)-x\bigr)^2\le\bigl(x-\tfrac12\bigr)^2$ on $(0,1)$.
--
--   Let $g:\mathbb R\to\mathbb R$ be measurable with $0\le g\le1$ on $[0,1]$, and suppose that
--   $$\bigl(g(x)-x\bigr)^2\le\bigl(x-\tfrac12\bigr)^2\qquad\text{for all }x\in[0,1].$$
--   Then the aggregator that reads only the first expert's report, $f(x_1,x_2)=g(x_1)$, is minimax:
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--
--   Since $f(x,x)=g(x)$, the band is also necessary on $(0,1)$. For aggregators that ignore one expert, the diagonal band therefore characterizes minimaxity. For aggregators that use both reports, the band is not sufficient.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_single_report_band (g : ℝ → ℝ) (hm : Measurable g)
    (h01 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ g x ∧ g x ≤ 1)
    (hband : ∀ x ∈ Set.Icc (0:ℝ) 1, (g x - x) ^ 2 ≤ (x - 1 / 2) ^ 2) :
    RegGen.{u} (fun x₁ _ => g x₁) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
