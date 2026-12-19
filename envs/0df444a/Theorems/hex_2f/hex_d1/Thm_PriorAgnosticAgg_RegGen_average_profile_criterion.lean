-- Prove2me | Theorems.hex_2f.hex_d1.Thm_PriorAgnosticAgg_RegGen_average_profile_criterion
-- name    : PriorAgnosticAgg.RegGen_average_profile_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:16:37.574435+00:00
-- url     : https://prove2.me/theorems/2fd151d9-283c-5800-9f03-f5a2666a1c77
-- title:
--   One-variable minimax test for aggregators $h((x_1+x_2)/2)$
-- statement:
--   **A one-variable test for aggregators that depend only on the average.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2).
--
--   Let $h:\mathbb R\to\mathbb R$ be measurable, let $0\le c\le2$, and write $Y=A-\tfrac12$. Suppose that for every $A\in[0,1]$ we have $0\le h(A)\le1$ and
--   $$h(A)^2\ \le\ \tfrac14+cY+2cY^2,\qquad (1-h(A))^2\ \le\ \tfrac14-cY+2cY^2 .$$
--   Then the aggregator $f(x_1,x_2)=h\bigl(\tfrac{x_1+x_2}2\bigr)$ satisfies $R_{\mathrm{Gen}}(f)=\tfrac14$.
--
--   The test reduces minimaxity of any profile of the average to two inequalities in one variable. For $c=1$ the admissible band around the simple average has width of order $Y^2$. For $c=2$ it pins $h(A)=\tfrac12+2Y$ on $|Y|\le\tfrac14$: the steepest profile that the diagonal bound $|f(x,x)-x|\le|x-\tfrac12|$ allows. The extremized pools $A^k/(A^k+(1-A)^k)$ with $k\in[1,\tfrac85]$ pass the test with $c=k$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_average_profile_criterion (h : ℝ → ℝ) (c : ℝ) (hm : Measurable h)
    (c0 : 0 ≤ c) (c2 : c ≤ 2)
    (hh : ∀ A ∈ Set.Icc (0:ℝ) 1, 0 ≤ h A ∧ h A ≤ 1 ∧
      h A ^ 2 ≤ 1 / 4 + c * (A - 1 / 2) + 2 * c * (A - 1 / 2) ^ 2 ∧
      (1 - h A) ^ 2 ≤ 1 / 4 - c * (A - 1 / 2) + 2 * c * (A - 1 / 2) ^ 2) :
    RegGen.{u} (fun x₁ x₂ => h ((x₁ + x₂) / 2)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
