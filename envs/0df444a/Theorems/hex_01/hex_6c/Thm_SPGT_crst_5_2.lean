-- Prove2me | Theorems.hex_01.hex_6c.Thm_SPGT_crst_5_2
-- name    : SPGT.crst_5_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:01.457391+00:00
-- url     : https://prove2.me/theorems/016cf172-5b61-5ceb-b8bf-f06118ce991d
-- title:
--   CRST 5.2: Berge graphs containing $L(K_{3,3})$
-- statement:
--   Let $G$ be a Berge graph containing $L(K_{3,3})$ as an induced subgraph. Then either
--
--   1. $G$ is isomorphic to $L(K_{3,3})$, or
--   2. $G$ contains a nondegenerate appearance of $K_4$, or
--   3. $\overline G$ contains a nondegenerate appearance of $K_4$, or
--   4. $G$ admits a balanced skew partition.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 73, Theorem 5.2 (proved via 5.4 = 8.6)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect

open StrongPerfectGraph.Main

namespace SPGT

theorem crst_5_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hL : ContainsLK33 G) :
    IsLK33 G ∨ AppearsK4Nondegenerate G ∨ AppearsK4Nondegenerate Gᶜ ∨
      AdmitsBalancedSkewPartition G := by sorry

end SPGT
