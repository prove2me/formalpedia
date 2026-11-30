-- Prove2me | Theorems.hex_03.hex_1a.Thm_SPGT_S58_crst_8_6_noY
-- name    : SPGT.S58.crst_8_6_noY
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:41:19.584194+00:00
-- url     : https://prove2.me/theorems/031a04fd-9d7c-5c6c-a508-58e8fb41f3a8
-- title:
--   CRST 8.6 without major vertices: line graph, 2-join, or balanced skew partition
-- statement:
--   This is the part of the proof of CRST 8.6 (= 5.4) after claim (1), i.e. claim (2) and the final paragraph.
--
--   Let $G$ be a Berge graph and $J$ a 3-connected graph such that no $J$-enlargement has a nondegenerate appearance in $G$. Let $(S,N)$ be a maximal $J$-strip system in $G$ and let $R=(R_{uv})$ be a choice of rungs of $(S,N)$, forming an appearance $L(H_0)$ of $J$. Assume
--
--   1. if $L(H_0)$ is degenerate, then $H_0=J=K_{3,3}$ (every branch has length one), no $J$-enlargement appears in $G$, and $K_4$ has no nondegenerate appearance in the complement $\overline G$;
--   2. no appearance of $J$ in $G$ is overshadowed.
--
--   Suppose moreover that no vertex of $G$ is major with respect to $(S,N)$, and that for every connected set $F\subseteq V(G)\setminus V(S,N)$ the set of attachments of $F$ in $V(S,N)$ is *local* (contained in some $N_v$ or in some strip $S_{uv}$). Then
--
--   $$G=L(H_0),\quad\text{or } H_0\neq K_{3,3} \text{ and } G \text{ admits a proper 2-join},\quad\text{or } G \text{ admits a balanced skew partition.}$$
--
--   Together with claim (1) and 8.5 (which supplies the locality hypothesis) this proves 8.6.
--
--   **Formalization Note** $G=L(H_0)$ is expressed as: every vertex of $G$ lies on some rung $R_{uv}$; $H_0=K_{3,3}$ means $J\cong K_{3,3}$ and every rung is a single vertex.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), proof of 8.6, claim (2) and final paragraph, pp. 106-107

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_8_6_noY {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (hnoE : ¬ EnlargementAppearsNondeg J G)
    (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (R : W → W → List V) (hR : IsChoiceOfRungs J G S N R)
    (hdeg : IsDegenerateApp J R → IsK33App J R ∧ ¬ EnlargementAppears J G ∧ ¬ AppearsK4Nondegenerate Gᶜ)
    (hno : ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R')
    (hnoM : ∀ y, ¬ IsMajor J G S N y)
    (hloc : ∀ F : Set V, IsConnectedSet G F → (∀ f ∈ F, f ∉ ssVerts J S) →
      IsLocal J S N (attachments G F (ssVerts J S))) :
    (∀ x, x ∈ appVerts J R) ∨ (¬ IsK33App J R ∧ IsProperTwoJoin G) ∨
      AdmitsBalancedSkewPartition G := by sorry

end SPGT.S58
