-- Prove2me | Theorems.hex_33.hex_9d.Thm_STOC2027BoolCSP_Approximation_eq_6_val_le_sdp
-- name    : STOC2027BoolCSP.Approximation.eq_6_val_le_sdp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:03:08.710088+00:00
-- url     : https://prove2.me/theorems/339d0e0e-2930-5fc4-b5e7-53dd17783b67
-- title:
--   Relaxation (5) is a relaxation: $\\mathrm{val}_C(x)\\le\\mathrm{SDP}$
-- statement:
--   Let $C$ be an instance of signed $k$-conjunctions on $n$ Boolean variables with rational weights $w_C$, and let $\mathrm{SDP}$ be the value of the common-reference relaxation (5): the supremum of $f(G)=\sum_C w_C\,G_{z_C z_C}$ over positive semidefinite Gram matrices $G$ indexed by $e,d_1,\dots,d_n,z_C$ with $G_{ee}=G_{d_id_i}=1$, $G_{e z_C}=G_{z_Cz_C}$ and $G_{d_i z_C}=\sigma_{C,i}\,G_{z_C z_C}$ for each literal of $C$. Then for every assignment $x\in\{0,1\}^n$,
--   $$\mathrm{val}_C(x)=\sum_C w_C\,\mathbf 1[C(x)]\ \le\ \mathrm{SDP}.$$
--
--   This is equation (6): the relaxation is a relaxation, witnessed by the rank-one solution $e=1$, $d_i=\pm1$ according to $x_i$, $z_C=\mathbf 1[C(x)]$. Together with the solver guarantee (32) it gives $f(G)\ge \mathrm{OPT}-\tau$.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (Zheng-He-Xie), mission paper, Section 2, equation (6), p. 7

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline

namespace STOC2027BoolCSP.Approximation

/-- Equation (6), printed p. 7: the common-reference relaxation (5) is a relaxation. Every Boolean
assignment `x` gives the feasible rank-one Gram matrix of the vectors `e = 1`, `d_i = ±1`,
`z_C = 1[C(x)]`, whose objective is `val_C(x)`; hence `val_C(x) ≤ SDP`. -/
theorem eq_6_val_le_sdp (k : ℕ) (C : ConjInstance k) (x : Fin C.n → Bool) :
    C.val x ≤ C.sdpValue := by
  sorry

end STOC2027BoolCSP.Approximation
