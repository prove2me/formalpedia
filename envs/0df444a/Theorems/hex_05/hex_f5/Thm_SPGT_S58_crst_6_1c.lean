-- Prove2me | Theorems.hex_05.hex_f5.Thm_SPGT_S58_crst_6_1c
-- name    : SPGT.S58.crst_6_1c
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:27:05.415211+00:00
-- url     : https://prove2.me/theorems/05f509cb-6771-5f58-adf6-974137c30df8
-- title:
--   CRST 6.1 (major attachments), faithful to the printed statement
-- statement:
--   This is Theorem 6.1 of CRST exactly as printed in the Annals (the bars over $G$ in outcomes 2 and 3 are part of the source).
--
--   Let $G$ be Berge, $L(H)$ an appearance in $G$ of a 3-connected graph $J$, and $Y$ an anticonnected set of major vertices (vertices outside $L(H)$ whose neighbours saturate $L(H)$). Assume that the set of all $Y$-complete vertices in $L(H)$ does not saturate $L(H)$. Then one of the following holds:
--
--   1. $J=K_{3,3}$ or $K_4$, and there is an overshadowed appearance of $J$ in $G$;
--   2. $J=K_{3,3}$ or $K_4$, $L(H)$ is degenerate, and there is an overshadowed appearance of $J$ in $\overline G$;
--   3. $J=K_{3,3}$, $L(H)$ is degenerate, and some $J$-enlargement appears in $\overline G$;
--   4. $J=K_4$ and $|V(H)|=6$ (equivalently $|V(L(H))|=|E(H)|=8$);
--   5. $J=K_4$, $L(H)$ is degenerate, and there exist nonadjacent $y,y'\in Y$ such that, if the 4-cycle of $H$ through the branch vertices has edges $a\text{-}b\text{-}c\text{-}d$ in order and $p,q,r,s$ are the third edges of $H$ at the common ends of $\{a,b\},\{b,c\},\{c,d\},\{d,a\}$ respectively, then (up to symmetry) the neighbours of $y$ in $L(H)$ are $a,b,d,q,r$ and possibly $c$, and those of $y'$ are $b,c,d,p,s$ and possibly $a$.
--
--   This is the main theorem of CRST §6 on major attachments; it is used in 8.6 (where the hypothesis is that no $J$-enlargement appears in $\overline G$) and in 9.3.
--
--   **Formalization Note** Appearances are encoded by rung lists (definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$. An appearance in $\overline G$ is a rung system `R'` with `IsAppearance J Gᶜ R'`, and "overshadowed" is applied in $\overline G$ (`IsOvershadowed J Gᶜ R'`). This statement replaces the retired `SPGT.S58.crst_6_1`, whose outcomes 2 and 3 had lost the complement bars of the source (text-extraction error); the retired statement is false, see its description.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, pp. 85-86, Theorem 6.1 (outcomes 2 and 3 concern the complement $\overline G$)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_6_1c {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (hY : IsConnectedSet Gᶜ Y) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y}) :
    ((IsK33Graph J ∨ IsK4Graph J) ∧ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') ∨
    ((IsK33Graph J ∨ IsK4Graph J) ∧ IsDegenerateApp J R ∧
      ∃ R', IsAppearance J Gᶜ R' ∧ IsOvershadowed J Gᶜ R') ∨
    (IsK33Graph J ∧ IsDegenerateApp J R ∧ EnlargementAppears J Gᶜ) ∨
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
