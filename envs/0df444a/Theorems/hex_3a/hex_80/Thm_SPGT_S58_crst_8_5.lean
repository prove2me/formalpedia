-- Prove2me | Theorems.hex_3a.hex_80.Thm_SPGT_S58_crst_8_5
-- name    : SPGT.S58.crst_8_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:38.681652+00:00
-- url     : https://prove2.me/theorems/3a807918-81fd-5664-b91c-5f09fdff9b41
-- title:
--   CRST 8.5: attachments of minor components to a maximal strip system are local
-- statement:
--   Let $G$ be Berge, $J$ 3-connected, and $(S,N)$ a maximal $J$-strip system in $G$. Assume that no $J$-enlargement has a nondegenerate appearance in $G$, and that if $J=K_4$ then $(S,N)$ is nondegenerate and there is no overshadowed appearance of $J$ in $G$. Let $F\subseteq V(G)\setminus V(S,N)$ be connected, such that no member of $F$ is major with respect to $(S,N)$. Then the set of attachments of $F$ in $V(S,N)$ is local, i.e. it is contained in some $N_v$ ($v\in V(J)$) or in some strip $S_{uv}$ ($uv\in E(J)$).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 102, Theorem 8.5 (definitions pp. 98-100)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_8_5 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (hK4 : IsK4Graph J →
      IsNondegenerateSS J G S N ∧ ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R')
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hnm : ∀ f ∈ F, ¬ IsMajor J G S N f) :
    IsLocal J S N (attachments G F (ssVerts J S)) := by sorry

end SPGT.S58
