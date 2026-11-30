-- Prove2me | Theorems.hex_07.hex_f5.Thm_SPGT_S58_crst_6_1b
-- name    : SPGT.S58.crst_6_1b
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T11:08:33.049689+00:00
-- url     : https://prove2.me/theorems/07f5706d-ba3d-581b-a262-421601b60e2f
-- title:
--   CRST 6.1, corrected: anticonnected sets of major vertices
-- statement:
--   Let $G$ be Berge, $L(H)$ an appearance in $G$ of a 3-connected graph $J$, and $Y$ an anticonnected set of major vertices (vertices outside $L(H)$ whose neighbours saturate $L(H)$). Assume that the set of all $Y$-complete vertices does not saturate $L(H)$. Then either
--
--   1. $J=K_{3,3}$ or $K_4$, and there is an overshadowed appearance of $J$ in $G$; or
--   2. $J=K_{3,3}$, $L(H)$ is degenerate, and some $J$-enlargement appears in $G$ **or in $\overline G$**; or
--   3. $J=K_{3,3}$ or $K_4$, $L(H)$ is degenerate, and $K_4$ has a nondegenerate appearance in $\overline G$; or
--   4. $J=K_4$ and $|V(H)|=6$ (equivalently $|E(H)|=|V(L(H))|=8$); or
--   5. $J=K_4$, $L(H)$ is degenerate, and there exist nonadjacent $y,y'\in Y$ such that, if the 4-cycle of $H$ through the branch vertices has edges $a\text{-}b\text{-}c\text{-}d$ in order and $p,q,r,s$ are the third edges of $H$ at the common ends of $\{a,b\},\{b,c\},\{c,d\},\{d,a\}$ respectively, then (up to symmetry) the neighbours of $y$ in $L(H)$ are $a,b,d,q,r$ and possibly $c$, and those of $y'$ are $b,c,d,p,s$ and possibly $a$.
--
--   This is the main theorem of CRST §6 on major attachments, with the outcomes weakened so that the statement is true; in its application (proof of 8.6) the added outcomes are excluded by the hypotheses.
--
--   **Why the correction.** The source statement is false as printed: let $G_0$ consist of $L(K_{3,3})$ (sides $\{b,x_1,x_2\}$, $\{b_1,b_2,b_3\}$) together with two nonadjacent vertices $y_1,y_2$, where the edges of $K_{3,3}$ are split into perfect matchings $X=\{bb_3,x_1b_1,x_2b_2\}$, $X_1=\{bb_1,x_1b_2,x_2b_3\}$, $X_2=\{bb_2,x_2b_1,x_1b_3\}$, $y_1$ is adjacent to $X\cup X_2$ and $y_2$ to $X\cup X_1$. Then $G_0$ is Berge, $\overline{G_0}$ is the line graph of a bipartite subdivision of $K_{3,3}$ plus an edge, the only appearance of a 3-connected graph with at least nine edges in $G_0$ is $L(K_{3,3})$ itself, and $G_0$ has no balanced skew partition. With $J=K_{3,3}$, $L(H)=L(K_{3,3})$ and $Y=\{y_1,y_2\}$ it satisfies the hypotheses of the source's 6.1 but none of the source's outcomes (the $K_{3,3}$-enlargement appears only in $\overline{G_0}$).
--
--   **Formalization Note** Appearances are encoded by rung lists (see the definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, pp. 85-92, Theorem 6.1 and its proof, claim (7) (corrected outcome 2, added complement outcome)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_6_1b {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (hY : IsConnectedSet Gᶜ Y) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y}) :
    ((IsK33Graph J ∨ IsK4Graph J) ∧ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') ∨
    (IsK33Graph J ∧ IsDegenerateApp J R ∧ (EnlargementAppears J G ∨ EnlargementAppears J Gᶜ)) ∨
    ((IsK33Graph J ∨ IsK4Graph J) ∧ IsDegenerateApp J R ∧ AppearsK4Nondegenerate Gᶜ) ∨
    (IsK4Graph J ∧ (appVerts J R).ncard = 8) ∨
    (IsK4Graph J ∧ IsDegenerateApp J R ∧
      ∃ w₁ w₂ w₃ w₄ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      ∃ ea eb ec ed p q r s : V,
        R w₁ w₂ = [ea] ∧ R w₂ w₃ = [eb] ∧ R w₃ w₄ = [ec] ∧ R w₄ w₁ = [ed] ∧
        (R w₂ w₄).head? = some p ∧ (R w₃ w₁).head? = some q ∧
        (R w₄ w₂).head? = some r ∧ (R w₁ w₃).head? = some s ∧
        ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y' ∧ ¬ G.Adj y y' ∧
          G.Adj y ea ∧ G.Adj y eb ∧ G.Adj y ed ∧ G.Adj y q ∧ G.Adj y r ∧
          (∀ x ∈ appVerts J R, G.Adj y x →
            x = ea ∨ x = eb ∨ x = ec ∨ x = ed ∨ x = q ∨ x = r) ∧
          G.Adj y' eb ∧ G.Adj y' ec ∧ G.Adj y' ed ∧ G.Adj y' p ∧ G.Adj y' s ∧
          (∀ x ∈ appVerts J R, G.Adj y' x →
            x = ea ∨ x = eb ∨ x = ec ∨ x = ed ∨ x = p ∨ x = s)) := by sorry

end SPGT.S58
