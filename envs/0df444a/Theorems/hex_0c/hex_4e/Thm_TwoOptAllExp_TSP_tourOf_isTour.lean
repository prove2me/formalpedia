-- Prove2me | Theorems.hex_0c.hex_4e.Thm_TwoOptAllExp_TSP_tourOf_isTour
-- name    : TwoOptAllExp.TSP.tourOf_isTour
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:59:12.070202+00:00
-- url     : https://prove2.me/theorems/0c4ecddc-3aa8-512c-ab0f-079a72c4cd7b
-- title:
--   A valid assignment of states determines a tour of $G_n$
-- statement:
--   This is the "if" direction of the first assertion of Lemma 11: every valid assignment of states determines a tour.
--
--   Let $n\ge1$ and let $s$ be an assignment of states for $G_n$ (values $A_i,B_i,C_0\in\{0,1\}$, $D_i\in\{0,1,2\}$, $E_i\in\{0,\dots,4\}$, and $0$ on symbols that do not exist for $n$) satisfying the four conditions of Lemma 11:
--
--   1. $(D_i,E_i)\notin\{(0,2),(1,0),(1,3),(2,1),(2,4)\}$;
--   2. $D_i=2$ implies $A_i=0$;
--   3. $E_i=2$ implies $(B_{i-1},B_i)\ne(1,0)$;
--   4. $E_i\in\{3,4\}$ implies $B_i=1$,
--
--   for every $i\in[n-1]$. Then the edge set determined by $s$ — the fixed edges of Observation 8, the pairing of $F_0$ selected by $C_0$, the pairings of the upper and lower gadgets of Figs. 5 and 6, and the two edges at $C_n$ — is a Hamiltonian cycle of $G_n$.
-- source:
--   Heimann, Hoang, Hougardy, Closing All-Exp Gaps in Local Search for the TSP and Maximum Constraint Assignment (STOC 2027 #112), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/112.pdf, §4.3, Lemma 11, pp. 17-18

import Mathlib
import Definitions.hex_21.hex_01.Def_TwoOptAllExp_TSP_States

namespace TwoOptAllExp.TSP

/-- Lemma 11 ("if" direction of the first assertion), pp. 17-18: a valid assignment of states
determines a tour of `G_n`. -/
theorem tourOf_isTour (n : ℕ) (hn : 1 ≤ n) (s : Var → ℕ) (hs : IsAssignment n s)
    (hv : ValidStates n s) : IsTourOf (G n) (tourOf n s) := by sorry

end TwoOptAllExp.TSP
