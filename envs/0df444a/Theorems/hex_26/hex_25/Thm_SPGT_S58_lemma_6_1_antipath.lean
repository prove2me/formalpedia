-- Prove2me | Theorems.hex_26.hex_25.Thm_SPGT_S58_lemma_6_1_antipath
-- name    : SPGT.S58.lemma_6_1_antipath
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:25:57.932023+00:00
-- url     : https://prove2.me/theorems/2625d66e-8fe1-5720-a055-cf0b0e1be72f
-- title:
--   A minimal non-saturating anticonnected set of major vertices is an antipath
-- statement:
--   Let $L(H)$ be an appearance in a graph $G$ of a graph $J$, and let $Y$ be an anticonnected set of major vertices whose common neighbours do not saturate $L(H)$, minimal in the sense that the common neighbours of every anticonnected proper subset of $Y$ saturate $L(H)$. Then $Y$ is the vertex set of an antipath $Q$ of $G$ with at least two vertices, i.e. there is an induced path $Q=y_1\text{-}\cdots\text{-}y_2$ of $\overline G$ with $V(Q)=Y$ and $|Y|\ge 2$.
--
--   This is the structural step at the start of the proof of 6.1 in the source.
--
--   **Formalization Note** Appearances are encoded by rung lists (definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$. An antipath is an induced path of $\overline G$, listed as `Q`; `Q.tail` and `Q.dropLast` are $Y\setminus\{y_1\}$ and $Y\setminus\{y_2\}$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, pp. 86-92, proof of Theorem 6.1, p. 86

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_antipath {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (hY : IsConnectedSet Gᶜ Y) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y})
    (hmin : ∀ Z : Set V, Z ⊆ Y → Z ≠ Y → IsConnectedSet Gᶜ Z →
      Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Z}) :
    ∃ Q : List V, IsInducedPath Gᶜ Q ∧ 2 ≤ Q.length ∧ ∀ y, y ∈ Y ↔ y ∈ Q := by sorry

end SPGT.S58
