-- Prove2me | Theorems.hex_12.hex_20.Thm_SPGT_S58_crst_5_4b
-- name    : SPGT.S58.crst_5_4b
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:08:29.09354+00:00
-- url     : https://prove2.me/theorems/12204403-aeae-5e75-88b6-be2edbf690b2
-- title:
--   CRST 5.4 (= 8.6), corrected: a maximal appearance gives a line graph or a decomposition
-- statement:
--   Let $G$ be a Berge graph and $J$ a 3-connected graph such that no $J$-enlargement has a nondegenerate appearance in $G$. Let $L(H_0)$ be an appearance of $J$ in $G$ such that, if $L(H_0)$ is degenerate, then $H_0=J=K_{3,3}$, no $J$-enlargement appears in $G$, **and $K_4$ has no nondegenerate appearance in the complement $\overline G$**. Then either
--
--   1. $G=L(H_0)$, or
--   2. $H_0\ne K_{3,3}$ and $G$ admits a proper 2-join, or
--   3. $G$ admits a balanced skew partition.
--
--   This is the main theorem of CRST §§5–8, from which 5.1 and 5.2 follow; the extra hypothesis on $\overline G$ is available wherever the source applies it (in the proof of 5.2).
--
--   **Why the correction.** The source statement is false as printed: let $G_0$ consist of $L(K_{3,3})$ (sides $\{b,x_1,x_2\}$, $\{b_1,b_2,b_3\}$) together with two nonadjacent vertices $y_1,y_2$, where the edges of $K_{3,3}$ are split into perfect matchings $X=\{bb_3,x_1b_1,x_2b_2\}$, $X_1=\{bb_1,x_1b_2,x_2b_3\}$, $X_2=\{bb_2,x_2b_1,x_1b_3\}$, $y_1$ is adjacent to $X\cup X_2$ and $y_2$ to $X\cup X_1$. Then $G_0$ is Berge, $\overline{G_0}$ is the line graph of a bipartite subdivision of $K_{3,3}$ plus an edge, the only appearance of a 3-connected graph with at least nine edges in $G_0$ is $L(K_{3,3})$ itself, and $G_0$ has no balanced skew partition. With $J=K_{3,3}$ and $L(H_0)=L(K_{3,3})$ this graph satisfies all hypotheses of the source's 5.4 but none of its outcomes; it violates the added hypothesis, since $\overline{G_0}$ contains a nondegenerate appearance of $K_4$.
--
--   **Formalization Note** Appearances are encoded by rung lists (see the definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 76, Theorem 5.4, restated and proved as 8.6 on p. 105 (corrected: extra hypothesis in the degenerate case)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_5_4b {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (hnoE : ¬ EnlargementAppearsNondeg J G) (R : W → W → List V)
    (hR : IsAppearance J G R)
    (hdeg : IsDegenerateApp J R → IsK33App J R ∧ ¬ EnlargementAppears J G ∧ ¬ AppearsK4Nondegenerate Gᶜ) :
    (∀ x, x ∈ appVerts J R) ∨ (¬ IsK33App J R ∧ IsProperTwoJoin G) ∨
      AdmitsBalancedSkewPartition G := by sorry

end SPGT.S58
