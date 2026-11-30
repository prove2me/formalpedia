-- Prove2me | Theorems.hex_05.hex_62.Thm_SPGT_S58_threeConn_K4_K33
-- name    : SPGT.S58.threeConn_K4_K33
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:39.686302+00:00
-- url     : https://prove2.me/theorems/05625de4-ac27-5499-884b-a9222d809947
-- title:
--   $K_4$ and $K_{3,3}$ are 3-connected
-- statement:
--   The complete graph $K_4$ and the complete bipartite graph $K_{3,3}$ are both 3-connected: each has at least four vertices, and deleting any set of at most two vertices leaves a connected graph.
--
--   This is the basic fact that lets the theorems of CRST §§5–8 about appearances of 3-connected graphs be applied to $J=K_4$ and $J=K_{3,3}$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 74 (convention on k-connectivity), used in the proofs of 5.1 and 5.2 on p. 76

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem threeConn_K4_K33 : IsThreeConn (⊤ : SimpleGraph (Fin 4)) ∧ IsThreeConn K33 := by sorry

end SPGT.S58
