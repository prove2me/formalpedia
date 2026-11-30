-- Prove2me | Theorems.hex_2c.hex_3c.Thm_SPGT_S58q_overshadowed_rungs
-- name    : SPGT.S58q.overshadowed_rungs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:57.462247+00:00
-- url     : https://prove2.me/theorems/2c3ca44c-7fcd-5a74-87f4-458015ac131c
-- title:
--   Overshadowed appearances in rung form
-- statement:
--   This lemma translates the notion of an overshadowed appearance (CRST, p. 85) from the language of subdivisions into the language of rungs.
--
--   Let $J$ be a 3-connected graph, let $H$ be a bipartite subdivision of $J$, and let $e$ be an embedding of the line graph $L(H)$ as an induced subgraph of a graph $G$. Suppose this appearance is overshadowed: some branch $B$ of $H$ has odd length at least $3$, with ends $b_1,b_2$, and some vertex $x$ of $G$ is nonadjacent to at most one vertex of $e(\delta_H(b_1))$ and to at most one vertex of $e(\delta_H(b_2))$.
--
--   Then there is a family of rungs $R_{uv}$ ($uv\in E(J)$) forming an appearance of $J$ in $G$ in the rung encoding (each $R_{uv}$ is the induced path $e(L(B_{uv}))$ of $G$ formed by the edges of the branch $B_{uv}$ of $H$), and this rung appearance is overshadowed: there is an edge $c_1c_2$ of $J$ whose rung has odd length at least $3$, and a vertex $y$ of $G$ nonadjacent to at most one vertex of $N_{c_1}$ and at most one vertex of $N_{c_2}$, where $N_c$ is the set of first vertices of the rungs at $c$.
--
--   This is the bridge needed to apply the rung-form version of CRST 7.5 to the subdivision-form statement.
--
--   **Formalization Note** Since $J$ is 3-connected every vertex of $J$ has degree at least three, so the branches of $H$ are exactly the tracks $P_{uv}$ replacing the edges of $J$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), p. 74-75 (appearances), p. 85 (overshadowed), statement 7.5

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed

namespace SPGT.S58q

theorem overshadowed_rungs {W V U : Type*} [Fintype W] [Fintype V] [Fintype U]
    (G : SimpleGraph V) (J : SimpleGraph W) (hJ : StrongPerfectGraph.LineGraph.IsThreeConnected J)
    (H : SimpleGraph U) (hsub : StrongPerfectGraph.LineGraph.IsSubdivision J H) (hbip : H.IsBipartite)
    (e : H.lineGraph ↪g G) (hov : StrongPerfectGraph.LineGraph.IsOvershadowed H G e) :
    ∃ R : W → W → List V, SPGT.IsAppearance J G R ∧ SPGT.IsOvershadowed J G R := by sorry

end SPGT.S58q
