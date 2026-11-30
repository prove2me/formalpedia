-- Prove2me | Theorems.hex_48.hex_6a.Thm_SPGT_minimum_imperfect_no_even_pair
-- name    : SPGT.minimum_imperfect_no_even_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:01.751138+00:00
-- url     : https://prove2.me/theorems/486a8c78-a0ab-5364-b764-4ec85d0effc0
-- title:
--   A minimum imperfect graph has no even pair
-- statement:
--   Let $G$ be a minimum imperfect graph (a Berge non-perfect graph such that every Berge graph with fewer vertices is perfect). Then $G$ has no even pair: for any two distinct nonadjacent vertices $x,y$ there is an induced path of odd length between them.
--
--   This is Meyniel's even pair lemma (H. Meyniel, A new property of critical imperfect graphs and some consequences, European J. Combin. 8 (1987)), cited as [7] in Chudnovsky–Seymour.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Seymour, Even pairs in Berge graphs, J. Combin. Theory Ser. B 99 (2009) 370-377, https://web.math.princeton.edu/~pds/papers/evenpairs/paper.pdf, proof of 1.1 (citing Meyniel, Europ. J. Combin. 8 (1987) 313–316)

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

theorem minimum_imperfect_no_even_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsMinimumImperfect G) (x y : V) : ¬ IsEvenPair G x y := by sorry

end SPGT
