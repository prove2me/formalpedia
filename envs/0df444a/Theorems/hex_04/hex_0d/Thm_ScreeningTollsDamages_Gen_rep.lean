-- Prove2me | Theorems.hex_04.hex_0d.Thm_ScreeningTollsDamages_Gen_rep
-- name    : ScreeningTollsDamages.Gen.rep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:57:33.207671+00:00
-- url     : https://prove2.me/theorems/040d8e2f-0920-59e7-b267-d5be787e39b2
-- title:
--   Good-specific indirect utilities represent an IC mechanism
-- statement:
--   Let $M=(c,x,y)$ be a well-formed deterministic direct mechanism on the type square $T=[0,L]^2$ ($L\ge 0$) that satisfies (IC) and (IR). Define the good-specific indirect utilities through the types with a zero value for the other good,
--   $$U_A(a) := u_{(a,0)}(a,0), \qquad U_B(b) := u_{(0,b)}(0,b).$$
--   Then:
--
--   1. every type $(a,b)\in T$ gets $u_{(a,b)}(a,b) = \max\{U_A(a),\,U_B(b)\}$;
--   2. $U_A(0)=U_B(0)=0$;
--   3. $U_A$ and $U_B$ are convex on $[0,L]$, non-decreasing and $1$-Lipschitz there: $0\le U(y)-U(x)\le y-x$ for $0\le x\le y\le L$;
--   4. a type with $U_B(b) < U_A(a)$ receives good $A$, a type with $U_A(a)<U_B(b)$ receives good $B$, and a type with positive utility participates.
--
--   This is the boundary representation behind Proposition 2 and Lemma 2: the utility of an agent choosing a good depends only on her value for that good, and agents pick the larger of the two indirect utilities.
--
--   **Formalization Note** Stated on a general square $[0,L]^2$ (the baseline model has $L=1$; Section 7 uses $L = 1/\underline r$) so that it serves Theorem 1 and Corollaries 2 and 3 at once.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Section 5 (p. 10, definition of U_A, U_B) and Proposition 2 (p. 11) with its proof in Appendix C.2 (p. 39)

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

open MeasureTheory

namespace ScreeningTollsDamages
namespace Gen

open Mechanism

theorem rep {L : ℝ} (hL : 0 ≤ L) (M : Mechanism) (hW : M.WellFormed (typeSquare L))
    (hIC : M.IsIC (typeSquare L)) (hIR : M.IsIR (typeSquare L)) :
    (∀ p ∈ typeSquare L, M.util p p = max (M.util (p.1, 0) (p.1, 0)) (M.util (0, p.2) (0, p.2))) ∧
    M.util (0, 0) (0, 0) = 0 ∧
    ConvexOn ℝ (Set.Icc 0 L) (fun a => M.util (a, 0) (a, 0)) ∧
    ConvexOn ℝ (Set.Icc 0 L) (fun b => M.util (0, b) (0, b)) ∧
    (∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y →
      M.util (x, 0) (x, 0) ≤ M.util (y, 0) (y, 0) ∧ M.util (y, 0) (y, 0) - M.util (x, 0) (x, 0) ≤ y - x) ∧
    (∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y →
      M.util (0, x) (0, x) ≤ M.util (0, y) (0, y) ∧ M.util (0, y) (0, y) - M.util (0, x) (0, x) ≤ y - x) ∧
    (∀ p ∈ typeSquare L, M.util (0, p.2) (0, p.2) < M.util (p.1, 0) (p.1, 0) → M.good p = some Good.A) ∧
    (∀ p ∈ typeSquare L, M.util (p.1, 0) (p.1, 0) < M.util (0, p.2) (0, p.2) → M.good p = some Good.B) ∧
    (∀ p ∈ typeSquare L, 0 < M.util p p → M.good p ≠ none) := by sorry

end Gen
end ScreeningTollsDamages
