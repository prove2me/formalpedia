-- Prove2me | Theorems.hex_23.hex_88.Thm_SPGT_S58_lemma_6_1_even_claim8
-- name    : SPGT.S58.lemma_6_1_even_claim8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:06:36.826285+00:00
-- url     : https://prove2.me/theorems/2388ff95-0ee1-511e-860c-0e889be40e90
-- title:
--   CRST 6.1, claim (8): an even antipath forces $X_1$–$X_2$ adjacency
-- statement:
--   Let $G$ be a Berge graph and let $Q=y_1\cdots y_2$ be an induced path of $\overline G$ (an antipath of $G$) with at least three vertices and an even number of edges. Let $h_1,h_2$ be vertices of $G$ such that
--
--   1. $h_1$ is adjacent in $G$ to every vertex of $Q\setminus\{y_1\}$ but not to every vertex of $Q$;
--   2. $h_2$ is adjacent in $G$ to every vertex of $Q\setminus\{y_2\}$ but not to every vertex of $Q$.
--
--   Then $h_1$ and $h_2$ are adjacent in $G$:
--   $$h_1h_2\in E(G).$$
--
--   In the proof of CRST 6.1 with $Y=V(Q)$ even, this is claim (8): every edge of $H$ in $X_1$ meets every edge of $H$ in $X_2$ (otherwise $Q$ extends through $h_2,h_1$ to an odd antihole).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 89, proof of 6.1, claim (8)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_even_claim8 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ3 : 3 ≤ Q.length) (heven : Even (Q.length - 1))
    (h₁ h₂ : V) (hc₁ : ∀ y ∈ Q.tail, G.Adj h₁ y) (hn₁ : ∃ y ∈ Q, ¬ G.Adj h₁ y)
    (hc₂ : ∀ y ∈ Q.dropLast, G.Adj h₂ y) (hn₂ : ∃ y ∈ Q, ¬ G.Adj h₂ y) :
    G.Adj h₁ h₂ := by sorry

end SPGT.S58
