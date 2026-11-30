-- Prove2me | Theorems.hex_10.hex_6f.Thm_SPGT_crst_13_4
-- name    : SPGT.crst_13_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:02.252386+00:00
-- url     : https://prove2.me/theorems/106f482c-2892-513b-97ea-2091893db745
-- title:
--   CRST 13.4: the long odd prism
-- statement:
--   Let $G$ be a Berge graph such that $K_4$ appears in neither $G$ nor $\overline G$. Suppose that $G$ contains a long odd prism (a prism whose three paths have odd length, at least one of them of length $\ge 3$) as an induced subgraph. Then either one of $G,\overline G$ admits a proper 2-join, or $G$ admits a balanced skew partition, or $G$ admits an M-join (a proper homogeneous pair).
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 154, Theorem 13.4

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

theorem crst_13_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (h1 : ¬ AppearsK4 G) (h2 : ¬ AppearsK4 Gᶜ) (hP : ContainsLongOddPrism G) :
    IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ ∨ AdmitsBalancedSkewPartition G ∨ IsMJoin G := by sorry

end SPGT
