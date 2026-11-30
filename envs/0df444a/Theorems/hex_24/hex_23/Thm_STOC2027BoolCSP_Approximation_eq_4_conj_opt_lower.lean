-- Prove2me | Theorems.hex_24.hex_23.Thm_STOC2027BoolCSP_Approximation_eq_4_conj_opt_lower
-- name    : STOC2027BoolCSP.Approximation.eq_4_conj_opt_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:03:29.119956+00:00
-- url     : https://prove2.me/theorems/24236acf-6471-44ca-a53a-241cd8d8dccb
-- title:
--   Normalized conjunction instances have $\\mathrm{OPT}\\ge 2^{-k}$
-- statement:
--   Let $C$ be an instance of signed $k$-conjunctions on $n$ Boolean variables, each conjunction $C_j$ fixing $k$ distinct variables to prescribed values, with weights $w_j\ge 0$ normalized so that $\sum_j w_j=1$ (equation (4)). Then some assignment $x\in\{0,1\}^n$ satisfies
--   $$\mathrm{val}_C(x)=\sum_j w_j\,\mathbf 1[C_j(x)]\ \ge\ 2^{-k}.$$
--
--   Indeed a uniformly random assignment satisfies each conjunction with probability exactly $2^{-k}$. This is the lower bound $\mathrm{OPT}\ge 2^{-k}$ used in Section 7.4 to convert the additive losses $\tau$ and $\nu$ into a multiplicative loss $\varepsilon\,\mathrm{OPT}$.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (Zheng-He-Xie), mission paper, Section 2, equation (4), p. 6

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline

namespace STOC2027BoolCSP.Approximation

/-- Equation (4), printed p. 6: a normalized instance of signed `k`-conjunctions (nonnegative
weights summing to one) has an assignment of value at least `2^{-k}` (a uniformly random
assignment satisfies each conjunction with probability `2^{-k}`). -/
theorem eq_4_conj_opt_lower (k : ℕ) (C : ConjInstance k) (hC : C.Normalized) :
    ∃ x : Fin C.n → Bool, (1 : ℝ) / 2 ^ k ≤ C.val x := by
  sorry

end STOC2027BoolCSP.Approximation
