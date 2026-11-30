-- Prove2me | Theorems.hex_2e.hex_48.Thm_SPGT_S61_claim7_enlargement
-- name    : SPGT.S61.claim7_enlargement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:12:16.285133+00:00
-- url     : https://prove2.me/theorems/2e48b828-5571-452c-8e91-170934878394
-- title:
--   CRST 6.1, claim (7) corrected: a $K_{3,3}$-enlargement appears in $\overline G$
-- statement:
--   Throughout, $L(H)$ is an appearance in the Berge graph $G$ of a 3-connected graph $J$ ($H$ a bipartite subdivision of $J$; the vertices of $L(H)$ are the edges of $H$, and two of them *meet* iff they are adjacent in $G$), $Y=V(Q)$ is the vertex set of an antipath $Q$ with ends $y_1,y_2$ and $|Y|\ge 2$, every vertex of $Y$ is major, the set $X$ of $Y$-complete vertices does not saturate $L(H)$, and for $i=1,2$ the set $X\cup X_i$ of $(Y\setminus\{y_i\})$-complete vertices does saturate $L(H)$ ($X_i$ disjoint from $X$). This is the situation of the proof of CRST 6.1 after $Y$ is chosen minimal (definition `SPGT_S61`, predicate `Setting`). Suppose $Q$ is odd, $J=H=K_{3,3}$ (every branch has length one) and $X,X_1,X_2$ are three disjoint perfect matchings of $H$. Then $J=K_{3,3}$, $L(H)$ is degenerate, and a $J$-enlargement appears in $\overline G$.
--
--   In $\overline G$ the nine edges of $H$ again induce a line graph of $K_{3,3}$ in which $X_1$ and $X_2$ are the edge sets at two vertices on the same side, and $Q$ joins them; this gives an appearance of $K_{3,3}$ plus one edge. This is the third outcome of 6.1 (a $J$-enlargement appears in $\overline G$), exactly as asserted in claim (7) of the paper.
--
--   **Formalization Note.** Edges of $H$ are vertices of $L(H)$ (`appVerts`); an edge is incident with branch-vertex $u$ iff it lies in `appN J R u`; branches are the rungs `R u v` (length = number of edges of the branch).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 89, proof of 6.1, claim (7) (corrected)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

open StrongPerfectGraph.Main SPGT SPGT.S61

namespace SPGT.S61

theorem claim7_enlargement {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) (hS : Setting G J R Q)
    (hodd : Odd (Q.length - 1)) (hK : ConfigK33 G J R Q) :
    IsK33Graph J ∧ IsDegenerateApp J R ∧ EnlargementAppears J Gᶜ := by sorry

end SPGT.S61
