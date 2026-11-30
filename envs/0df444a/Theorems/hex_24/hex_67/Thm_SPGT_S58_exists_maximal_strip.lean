-- Prove2me | Theorems.hex_24.hex_67.Thm_SPGT_S58_exists_maximal_strip
-- name    : SPGT.S58.exists_maximal_strip
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:39.890172+00:00
-- url     : https://prove2.me/theorems/2467c68e-0fb5-5839-8e7c-17ddb4b34300
-- title:
--   Every strip system extends to a maximal one
-- statement:
--   Let $(S,N)$ be a $J$-strip system in a finite graph $G$. Then there is a maximal $J$-strip system $(S',N')$ extending it: $V(S,N)\subseteq V(S',N')$, $S'_{uv}\cap V(S,N)=S_{uv}$ for every edge $uv$ of $J$, and $N_v\subseteq N'_v$ for every vertex $v$ of $J$.
--
--   This is the step 'enlarge it to a maximal $J$-strip system' in the proof of CRST 8.6.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 102 (maximal strip systems), p. 105 proof of 8.6

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem exists_maximal_strip {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (J : SimpleGraph W) (G : SimpleGraph V)
    (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N) :
    ∃ (S' : W → W → Set V) (N' : W → Set V), IsMaximalSS J G S' N' ∧
      ssVerts J S ⊆ ssVerts J S' ∧ (∀ u v, J.Adj u v → S' u v ∩ ssVerts J S = S u v) ∧
      ∀ v, N v ⊆ N' v := by sorry

end SPGT.S58
