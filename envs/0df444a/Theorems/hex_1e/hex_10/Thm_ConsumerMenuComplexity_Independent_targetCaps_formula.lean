-- Prove2me | Theorems.hex_1e.hex_10.Thm_ConsumerMenuComplexity_Independent_targetCaps_formula
-- name    : ConsumerMenuComplexity.Independent.targetCaps_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:25.364556+00:00
-- url     : https://prove2.me/theorems/1e10d352-60cd-5a65-8722-b77f85941ba1
-- title:
--   Explicit ex-ante caps of the target menu
-- statement:
--   Let $D=D_1\times U(0,1)$ with $D_1$ the law of density $f_1$ in (19), and let $\alpha_i=\mathbb E_D[x_i^{M^*}]$ be the expected allocations of the target menu $M^*$ of (14). Then $\alpha_1,\alpha_2\in[0,1]$ and
--
--   $$\alpha_1=\int_0^2 f_1(v)\,r(v)\,\frac{1+v}{4}\,dv+\int_2^\infty f_1(v)\,dv,\qquad \alpha_2=\int_0^2 f_1(v)\,\big(1-r(v)\big)\,dv,$$
--
--   where $r(v)=v/4+v^2/8$ and $r'(v)=(1+v)/4$ on $(0,2)$. For $0<v_1<2$ the buyer takes an item-1 option exactly when $v_2\le r(v_1)$, which has probability $r(v_1)$, and then receives item 1 with probability $r'(v_1)$; otherwise the buyer takes the free item-2 lottery. For $v_1>2$ the buyer always receives item 1. These are the caps of Theorem 5.1.
-- source:
--   Goldner–Mohan–Phung, On the Menu Complexity of Consumer Utility Maximization (STOC 2027 submission #10, Nov 3 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/10.pdf, proof of Theorem 5.1, PDF p.22 (printed p.21)

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped ENNReal NNReal

namespace ConsumerMenuComplexity.Independent

/-- The caps in the proof of Theorem 5.1, PDF p.21: validity and explicit expected allocations. -/
theorem targetCaps_formula :
    ValidCaps targetCaps ∧
    targetCaps 0 = (∫ v in Set.Ioo (0 : ℝ) 2, firstDensity v * targetUtility v * ((1 + v) / 4)) +
        (∫ v in Set.Ioi (2 : ℝ), firstDensity v) ∧
    targetCaps 1 = (∫ v in Set.Ioo (0 : ℝ) 2, firstDensity v * (1 - targetUtility v)) := by sorry

end ConsumerMenuComplexity.Independent
