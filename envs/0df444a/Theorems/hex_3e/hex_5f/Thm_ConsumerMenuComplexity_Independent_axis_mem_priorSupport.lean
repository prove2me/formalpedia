-- Prove2me | Theorems.hex_3e.hex_5f.Thm_ConsumerMenuComplexity_Independent_axis_mem_priorSupport
-- name    : ConsumerMenuComplexity.Independent.axis_mem_priorSupport
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:28.758069+00:00
-- url     : https://prove2.me/theorems/3e5ff78e-ea3c-568c-b679-181878b4fff2
-- title:
--   The positive $v_1$-axis lies in the support of the prior
-- statement:
--   Let $D=D_1\times U(0,1)$ be the constructed prior, with $D_1$ of density (19). For every $a>0$ the type $(a,0)$ lies in the topological support of $D$ on $[0,\infty)^2$: every open neighbourhood of $(a,0)$ has positive $D$-probability.
--
--   The density $f_1$ is positive on $(0,\infty)$ and $U(0,1)$ charges every interval $[0,\varepsilon)$. This is what lets the strict convexity of $u^M(\cdot,0)$ on $(0,2)$ force infinitely many distinct selected options on the support in Theorem 5.6.
-- source:
--   Goldner–Mohan–Phung, On the Menu Complexity of Consumer Utility Maximization (STOC 2027 submission #10, Nov 3 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/10.pdf, §2.1 (menu complexity on the support) and footnote 5, Theorem 5.6, PDF p.8 and p.21

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped ENNReal NNReal

namespace ConsumerMenuComplexity.Independent

/-- Every positive point of the `v₂ = 0` axis lies in the topological support of the
constructed prior (density (19) is positive on `(0,∞)` and `U(0,1)` charges every `[0,ε)`). -/
theorem axis_mem_priorSupport (a : ℝ≥0) (ha : 0 < a) :
    typeAt a 0 ∈ priorSupport constructedPrior := by sorry

end ConsumerMenuComplexity.Independent
