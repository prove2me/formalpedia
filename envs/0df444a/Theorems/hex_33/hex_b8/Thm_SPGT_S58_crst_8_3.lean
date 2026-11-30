-- Prove2me | Theorems.hex_33.hex_b8.Thm_SPGT_S58_crst_8_3
-- name    : SPGT.S58.crst_8_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:39.48852+00:00
-- url     : https://prove2.me/theorems/33b83f0a-24a7-4cbc-af5d-73cc6cac6afb
-- title:
--   CRST 8.3: every choice of rungs of a nondegenerate strip system is a nondegenerate appearance
-- statement:
--   Let $(S,N)$ be a nondegenerate $J$-strip system in a Berge graph $G$, where $J$ is 3-connected. If there is no overshadowed appearance of $J$ in $G$, then for every choice of rungs $R_{uv}$ ($uv\in E(J)$, each $R_{uv}$ a $uv$-rung), the line graph they form is a nondegenerate appearance of $J$ in $G$.
--
--   Here a strip system is nondegenerate if some choice of rungs forms a nondegenerate appearance. (That every choice of rungs forms an appearance at all uses 8.1: all $uv$-rungs have lengths of the same parity.)
--
--   **Formalization Note** Appearances are encoded by rung lists (see the definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, pp. 98-99, Theorems 8.1-8.3

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_8_3 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (hnd : IsNondegenerateSS J G S N)
    (hno : ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') (R : W → W → List V)
    (hR : IsChoiceOfRungs J G S N R) : IsAppearance J G R ∧ ¬ IsDegenerateApp J R := by sorry

end SPGT.S58
