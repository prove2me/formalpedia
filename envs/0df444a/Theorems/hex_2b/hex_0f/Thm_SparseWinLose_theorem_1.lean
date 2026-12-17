-- Prove2me | Theorems.hex_2b.hex_0f.Thm_SparseWinLose_theorem_1
-- name    : SparseWinLose.theorem_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:50:08.381495+00:00
-- url     : https://prove2.me/theorems/2b0ff967-4ed6-5a1c-b18c-d886d9179310
-- title:
--   Theorem 1: $\varepsilon$-RePolymatrix is PPAD-hard for every $0<\varepsilon<1/2$
-- statement:
--   For every $\varepsilon$ with $0<\varepsilon<1/2$, finding an $\varepsilon$-well-supported Nash equilibrium of a two-action polymatrix game in the restricted class of Definition 5.1 (payoffs in $\{0,1,2\}$, diagonal or anti-diagonal sub-game matrices, bipartite interaction graph, in- and out-degree at most two) is PPAD-hard: every problem of PPAD reduces to it by a polynomial-time search reduction.
--
--   Differences from the source:
--   - encoding: games and equilibria over the reals; PPAD-hardness undefined in the paper → rational games and answers coded by the published encRatMatrix / encRatVec / encRatRect; PPAD-hardness is CEPolytopeHard.PPADHard (every PPAD problem reduces by a polynomial-time search reduction); reason: Lean convention for search problems on bit strings; rational games have rational equilibria, so no instance changes
--   - encoding: the entries $A^{ii}$ are not defined → $A^{ii}=0$ in a valid instance; reason: a game needs one code; utilities ignore $A^{ii}$
--   - reading: "for all ε < 1/2" with "for a given ε > 0" → $0<\varepsilon<1/2$, $\varepsilon$ a fixed constant; reason: Definition 5.1 states the problem for a given $\varepsilon>0$
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Theorem 1, p. 11 (PDF 13)

import Mathlib
import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems

set_option autoImplicit false

namespace SparseWinLose

/-- **Theorem 1** (Batziou, Fearnley, Ghosh and Savani, *The Complexity of Sparse Win-Lose Bimatrix
Games*, arXiv:2602.18380v2, Theorem 1, p. 11 (PDF 13)): "The ε-RePolymatrix problem is PPAD-hard
for all ε < 1/2."

For every `ε` with `0 < ε < 1/2`, the problem `RePolymatrix ε` (find an ε-WSNE of a two-action
polymatrix game of the restricted class of Definition 5.1) is PPAD-hard: every problem of PPAD
reduces to it by a polynomial-time search reduction (`CEPolytopeHard.PPADHard`).

**Formalization Note** `0 < ε` is the problem's own "for a given ε > 0" (Definition 5.1, p. 11);
`ε` is a fixed constant. PPAD-hardness is the published `CEPolytopeHard.PPADHard`; the paper's
proof reduces from PureCircuit (Appendix A), which is a proof obligation, not a premise. -/
theorem theorem_1 (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    CEPolytopeHard.PPADHard (RePolymatrix ε) := by sorry

end SparseWinLose
