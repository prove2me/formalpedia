-- Prove2me | Theorems.hex_33.hex_66.Thm_AntisymEnt_appendix_b_lp_values
-- name    : AntisymEnt.appendix_b_lp_values
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:17.129481+00:00
-- url     : https://prove2.me/theorems/3366d89e-7cfb-5ef8-b5c0-521109240287
-- title:
--   Appendix B, LP values (p. 22) — $\zeta_1=\zeta_2=\frac12$, $\zeta_4=\frac14$, $\zeta_6=\frac17$, $\zeta_8=\frac5{66}$, $\zeta_{10}=\frac{12}{283}$, $\zeta_{12}=\frac{26}{1119}$
-- statement:
--   The optimal values of the linear programme (18) are $\zeta_1=\tfrac12$, attained at $p_{[1111]}=0$, $p_{[22]}=1$; $\zeta_2=\tfrac12$, attained at $p=(\tfrac13,0,0,\tfrac23)$ on $([1111][1111],[1111][22],[22][1111],[22][22])$; and
--   $$\zeta_4=\tfrac14,\quad\zeta_6=\tfrac17,\quad\zeta_8=\tfrac5{66},\quad\zeta_{10}=\tfrac{12}{283},\quad\zeta_{12}=\tfrac{26}{1119}.$$
--
--   Differences from the source:
--   - reading: values "one can confirm (using a computer)", given to six digits for n = 8, 10, 12 → exact rational optimal values of the LP (18); reason: the paper prints them as the fractions 5/66, 12/283, 26/1119; each equality is a pair of finite primal and dual certificates
--   - encoding: "the optimal solution is p" → p is feasible and attains the value; reason: together with ζ = value this is optimality
--   - encoding: max in (18) → sSup of the objective over the feasible set; reason: the feasible set is a nonempty bounded polytope, so the supremum is the maximum
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Appendix B, LP values (p. 22), p. 22

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures
import Definitions.hex_45.hex_84.Def_AntisymEnt_Relaxation

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Appendix B, LP values** (arXiv:0910.4151v5, p. 22). The optimal values of the LP (18):
`ζ_1 = 1/2`, attained at `p_[1111] = 0`, `p_[22] = 1`; `ζ_2 = 1/2`, attained at
`p = (1/3, 0, 0, 2/3)` on `([1111][1111], [1111][22], [22][1111], [22][22])`; and `ζ_4 = 1/4`,
`ζ_6 = 1/7`, `ζ_8 = 5/66`, `ζ_10 = 12/283`, `ζ_12 = 26/1119`. -/
theorem appendix_b_lp_values :
    zetaN 1 = 1 / 2 ∧
    ZetaNFeasible 1 (fun y => if y 0 = Lab2.a22 then 1 else 0) ∧
    lpObj tVec2 1 (fun y => if y 0 = Lab2.a22 then 1 else 0) = 1 / 2 ∧
    zetaN 2 = 1 / 2 ∧
    ZetaNFeasible 2 (fun y => if y = ![Lab2.a1111, Lab2.a1111] then 1 / 3
      else if y = ![Lab2.a22, Lab2.a22] then 2 / 3 else 0) ∧
    lpObj tVec2 2 (fun y => if y = ![Lab2.a1111, Lab2.a1111] then 1 / 3
      else if y = ![Lab2.a22, Lab2.a22] then 2 / 3 else 0) = 1 / 2 ∧
    zetaN 4 = 1 / 4 ∧ zetaN 6 = 1 / 7 ∧ zetaN 8 = 5 / 66 ∧ zetaN 10 = 12 / 283 ∧
    zetaN 12 = 26 / 1119 := by sorry

end AntisymEnt
