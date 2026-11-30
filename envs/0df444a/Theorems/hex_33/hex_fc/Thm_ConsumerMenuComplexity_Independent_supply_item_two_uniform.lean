-- Prove2me | Theorems.hex_33.hex_fc.Thm_ConsumerMenuComplexity_Independent_supply_item_two_uniform
-- name    : ConsumerMenuComplexity.Independent.supply_item_two_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:27.704712+00:00
-- url     : https://prove2.me/theorems/33fcb56e-f608-54e6-83c9-99c6dc56872b
-- title:
--   Item-2 supply under $U(0,1)$ equals a utility gap (eq. (5))
-- statement:
--   Let $D_1$ be any probability law of the first value and let $v_2\sim U(0,1)$ be independent of $v_1$. For every admissible mechanism $M$ (incentive compatible, individually rational, unit-demand, nonnegative payments, measurable rules), the function $a\mapsto u^M(a,1)-u^M(a,0)$ is $D_1$-integrable and
--
--   $$\mathbb E_{D_1\times U(0,1)}\big[x_2^M(v_1,v_2)\big]=\int \big(u^M(a,1)-u^M(a,0)\big)\,dD_1(a).$$
--
--   This is the integrated form of equation (5) of the source: for fixed $v_1$, incentive compatibility makes $x_2^M(v_1,\cdot)$ a subgradient of the convex function $u^M(v_1,\cdot)$, so its integral over $[0,1]$ is the utility difference between $v_2=1$ and $v_2=0$. It is the supply identity for item 2 used in Lemmas 5.2 and 5.4 and in equation (12).
-- source:
--   Goldner–Mohan–Phung, On the Menu Complexity of Consumer Utility Maximization (STOC 2027 submission #10, Nov 3 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/10.pdf, §5.1.1, equation (5), PDF p.16 (printed p.15)

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped ENNReal NNReal

namespace ConsumerMenuComplexity.Independent

/-- Equation (5), PDF p.16: with `D₂ = U(0,1)`, the expected item-2 allocation is the
utility gap between `v₂ = 1` and `v₂ = 0`, for every first-coordinate law. -/
theorem supply_item_two_uniform (D₁ : Measure ℝ≥0) [IsProbabilityMeasure D₁]
    (M : Mechanism) (hM : Admissible M) :
    Integrable (fun a : ℝ≥0 => utility M (typeAt a 1) - utility M (typeAt a 0)) D₁ ∧
    supply (productLaw D₁ uniformLaw) M 1 =
      ∫ a, (utility M (typeAt a 1) - utility M (typeAt a 0)) ∂D₁ := by sorry

end ConsumerMenuComplexity.Independent
