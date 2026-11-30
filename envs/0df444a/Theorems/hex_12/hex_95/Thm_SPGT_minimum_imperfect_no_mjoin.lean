-- Prove2me | Theorems.hex_12.hex_95.Thm_SPGT_minimum_imperfect_no_mjoin
-- name    : SPGT.minimum_imperfect_no_mjoin
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:02.638677+00:00
-- url     : https://prove2.me/theorems/1295f47b-0782-550a-8061-14c6a8058adc
-- title:
--   A minimum imperfect graph has no M-join
-- statement:
--   Let $G$ be a minimum imperfect graph. Then $G$ admits no M-join: there are no disjoint nonempty sets $A,B$ such that every vertex of $A$ has a neighbour and a nonneighbour in $B$ and vice versa, every other vertex is complete or anticomplete to each of $A$ and $B$, and all four classes of outside vertices (complete/anticomplete to $A$, complete/anticomplete to $B$) are nonempty.
--
--   This is the homogeneous pair theorem of Chvátal and Sbihi (Bull-free Berge graphs are perfect, Graphs Combin. 3 (1987)), cited as [7] in CRST p. 56.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 56 (citing Chvátal–Sbihi, Graphs Combin. 3 (1987) 127–139); arXiv math/0212070 p. 3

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

theorem minimum_imperfect_no_mjoin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsMinimumImperfect G) : ¬ IsMJoin G := by sorry

end SPGT
