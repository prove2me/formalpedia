-- Prove2me | Theorems.hex_3b.hex_4b.Thm_OpenProblems_QEDM100_claim
-- name    : OpenProblems.QEDM100.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:52:35.075732+00:00
-- url     : https://prove2.me/theorems/3b4b4527-ee7a-42a4-9bf0-50e283bd9409
-- title:
--   Alternating quotients of knot groups
-- statement:
--   Let $K\subset S^3$ be a nontrivial (tame) knot and $G_K=\pi_1(S^3\setminus K)$. Claim: for every nontrivial $K$ there is $N(K)$ such that $G_K$ surjects onto $A_n$ for all $n\ge N(K)$. Prove or disprove (a disproof is a nontrivial knot whose group fails to surject onto $A_n$ for infinitely many $n$). Data (exhaustive search over pairs of conjugate even permutations, meridians $x,y$ with $wx=yw$): for the trefoil ($w=xy$) a surjection exists exactly for $n=5$ and $n\ge9$, since every surjection kills the centre and factors through $\mathrm{PSL}_2(\mathbb Z)\cong C_2*C_3$, and Miller proved $(2,3)$-generation of $A_n$ for $n\ne3,6,7,8$. For the figure-eight knot ($w=x^{-1}yxy^{-1}$) a surjection exists for $n=6,9,10$ and not for $n=5,7,8$. Further questions (not part of the formal claim): bound $N(K)$ in terms of the crossing number; weaker, prove that $G_K$ surjects onto $A_n$ for infinitely many $n$, or even for one $n\ge5$; is $N(4_1)=9$, i.e. does $G_{4_1}$ surject onto $A_n$ for every $n\ge9$? Board target (the Lean Claim): existence of $N(K)$ for every nontrivial polygonal knot; no bound on $N(K)$ in terms of crossing number is asked.
-- source:
--   QED open problem QED-M100, https://floration.github.io/QED/#QED-M100

import Mathlib
import Definitions.hex_2f.hex_d0.Def_QED_M100

namespace OpenProblems.QEDM100
theorem claim : Claim := by sorry
end OpenProblems.QEDM100
