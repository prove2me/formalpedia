-- Prove2me | Theorems.hex_2a.hex_ea.Thm_SPGT_crst_14_3
-- name    : SPGT.crst_14_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:37:48.412505+00:00
-- url     : https://prove2.me/theorems/2aea730d-56c7-4f1a-b8e7-7d8db4cc0f61
-- title:
--   CRST 14.3: the double diamond
-- statement:
--   Let $G\in F_5$ (Berge, no appearance of $K_4$ in $G$ or $\overline G$, no long prism in $G$ or $\overline G$). If $G$ contains a double diamond as an induced subgraph, then either one of $G,\overline G$ admits a proper 2-join, or $G$ admits a balanced skew partition.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 157, Theorem 14.3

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

theorem crst_14_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (hD : ContainsDoubleDiamond G) :
    IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ ∨ AdmitsBalancedSkewPartition G := by sorry

end SPGT
