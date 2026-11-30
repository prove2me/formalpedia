-- Prove2me | Theorems.hex_3b.hex_96.Thm_SPGT_S58_lemma_6_1_even_c
-- name    : SPGT.S58.lemma_6_1_even_c
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:35:06.274513+00:00
-- url     : https://prove2.me/theorems/3b965881-ead6-54de-b188-7b2dc5c33346
-- title:
--   CRST 6.1, minimal $Y$, even antipath (faithful outcomes)
-- statement:
--   Let $G$ be Berge and $L(H)$ an appearance in $G$ of a 3-connected graph $J$ (rungs $R_{uv}$). Let $Q$ be an antipath (an induced path of $\overline G$) with at least two vertices and ends $y_1,y_2$, and $Y=V(Q)$. Suppose every vertex of $Y$ is major, the $Y$-complete vertices do not saturate $L(H)$, and for $i=1,2$ the $(Y\setminus\{y_i\})$-complete vertices saturate $L(H)$. If $Q$ is even (has an even number of edges), then one of the five outcomes of 6.1 holds:
--
--   1. $J\in\{K_{3,3},K_4\}$ and there is an overshadowed appearance of $J$ in $G$;
--   2. $J\in\{K_{3,3},K_4\}$, $L(H)$ is degenerate, and there is an overshadowed appearance of $J$ in $\overline G$;
--   3. $J=K_{3,3}$, $L(H)$ is degenerate, and a $J$-enlargement appears in $\overline G$;
--   4. $J=K_4$ and $|V(H)|=6$;
--   5. $J=K_4$, $L(H)$ is degenerate, and there are nonadjacent $y,y'\in Y$ whose neighbourhoods in $L(H)$ are as described in 6.1 ($a,b,d,q,r$ and possibly $c$; $b,c,d,p,s$ and possibly $a$).
--
--   This is the even case of the proof of 6.1, claims (1) and (8)-(13).
--
--   **Formalization Note.** The outcome list is that of `SPGT.S58.crst_6_1c` (the faithful statement of 6.1).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 85-92, statement 6.1 and claims (1), (8)-(13) of its proof

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_even_c {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ2 : 2 ≤ Q.length) (hQY : ∀ y, y ∈ Y ↔ y ∈ Q) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y})
    (hS1 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.tail}})
    (hS2 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.dropLast}})
    (heven : Even (Q.length - 1)) :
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
