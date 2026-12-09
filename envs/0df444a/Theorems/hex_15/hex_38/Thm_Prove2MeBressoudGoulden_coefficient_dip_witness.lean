-- Prove2me | Theorems.hex_15.hex_38.Thm_Prove2MeBressoudGoulden_coefficient_dip_witness
-- name    : Prove2MeBressoudGoulden.coefficient_dip_witness
-- status  : Proved
-- author  : @tbxy09
-- created : 2026-12-09T14:25:25.603714+00:00
-- url     : https://prove2.me/theorems/153845f1-d503-53eb-af44-33097ecbd39c
-- title:
--   A five-vertex inversion polynomial with coefficients 234, 232, 234
-- statement:
--   There exist a tournament $T$ on five vertices and nonnegative integer letter multiplicities $a=(a_1,\ldots,a_5)$ such that the inversion generating polynomial
--
--   $$F(q)=\sum_{W\in\mathcal M(a)}q^{\mathrm{INV}_T(W)}$$
--
--   has coefficients
--
--   $$[q^{10}]F(q)=234,\qquad [q^{11}]F(q)=232,\qquad [q^{12}]F(q)=234.$$
--
--   Here $\mathcal M(a)$ is the set of words with the prescribed multiplicities and $\mathrm{INV}_T$ counts ordered positions whose later letter beats the earlier one. These three coefficients isolate the finite counting assertion in Smara's Theorem 2 and provide a witness for testing coefficient unimodality.
-- source:
--   Yassine Smara, A counterexample to the Bressoud–Goulden unimodality conjecture (2026), Theorem 2 and Section 2. https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/results/bressoud-goulden-unimodality/PROOF.md

import Definitions.hex_b3.hex_27.Def_Prove2MeBressoudGoulden
open Prove2MeBressoudGoulden

theorem Prove2MeBressoudGoulden.coefficient_dip_witness :
    ∃ (T : Tournament 5) (a : Fin 5 → ℕ),
      (genPoly a (inv T)).coeff 10 = 234 ∧
      (genPoly a (inv T)).coeff 11 = 232 ∧
      (genPoly a (inv T)).coeff 12 = 234 := by sorry
