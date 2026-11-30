-- Prove2me | Theorems.hex_06.hex_2b.Thm_SPGT_S58_crst_5_8_claim1
-- name    : SPGT.S58.crst_5_8_claim1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:51.652733+00:00
-- url     : https://prove2.me/theorems/062b47a3-3ab6-572c-b321-fc965c87908c
-- title:
--   CRST 5.8 claim (1): two attachments forming a non-local set
-- statement:
--   Let $J$ be 3-connected and $L(H)$ an appearance of $J$ in $G$. If $X\subseteq V(L(H))$ is not local (not contained in any $N_v=\delta_H(v)$ nor in the vertex set of any $R_{uv}$), then there are $x_1,x_2\in X$ such that $\{x_1,x_2\}$ is not local.
--
--   This is statement (1) in the proof of 5.8.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 82, proof of 5.8, statement (1)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_5_8_claim1 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (X : Set V)
    (hX : X ⊆ appVerts J R) (hnl : ¬ IsLocal J (appS R) (appN J R) X) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ IsLocal J (appS R) (appN J R) {x₁, x₂} := by sorry

end SPGT.S58
