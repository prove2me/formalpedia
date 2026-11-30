-- Prove2me | Theorems.hex_1e.hex_80.Thm_SPGT_S58_crst_8_5_min
-- name    : SPGT.S58.crst_8_5_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:29:36.129773+00:00
-- url     : https://prove2.me/theorems/1e80eaae-4660-5f70-99b8-424186ada658
-- title:
--   CRST 8.5 for a minimal connected set (claims (2)–(6))
-- statement:
--   Let $G$ be a Berge graph, $J$ a 3-connected graph and $(S,N)$ a maximal $J$-strip system in $G$. Assume that no $J$-enlargement has a nondegenerate appearance in $G$, that $(S,N)$ is nondegenerate if $J=K_4$, and that every choice of rungs forms an appearance of $J$ which is nondegenerate if $J=K_4$. Let $F\subseteq V(G)\setminus V(S,N)$ be connected such that
--
--   1. for every $f\in F$ and every choice of rungs, forming $L(H)$, the neighbours of $f$ do not saturate $L(H)$ (this is claim (1) of 8.5);
--   2. $F$ is minimal: for every connected proper subset $F'\subsetneq F$, the set of attachments of $F'$ in $V(S,N)$ is local.
--
--   Then the set of attachments of $F$ in $V(S,N)$ is local, that is, contained in some $N_v$ or in some strip $S_{uv}$.
--
--   This is the body of the proof of CRST 8.5 after claim (1): claims (2)–(6) and the concluding odd-hole argument, which use CRST 5.8 and the maximality of the strip system.
--
--   **Formalization Note** Connectedness of $F$ is connectedness of the induced subgraph $G[F]$; the empty set counts as connected, and its attachment set is empty, hence local.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 8, pp. 102-105, proof of 8.5, claims (2)-(6) and the final paragraph

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_8_5_min {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (hK4 : IsK4Graph J → IsNondegenerateSS J G S N)
    (happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R))
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x})
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S))) :
    IsLocal J S N (attachments G F (ssVerts J S)) := by sorry

end SPGT.S58
