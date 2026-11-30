-- Prove2me | Theorems.hex_30.hex_2c.Thm_SPGT_S13_staircase_mjoin
-- name    : SPGT.S13.staircase_mjoin
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:58:29.041032+00:00
-- url     : https://prove2.me/theorems/302ca63f-06b7-509c-8d3c-993ac5a99455
-- title:
--   Final step of 13.4: a strongly maximal staircase gives an M-join
-- statement:
--   Let $G$ be a Berge graph with no appearance of $K_4$, no even prism, and no 1-breaker, 2-breaker or 3-breaker. Suppose $G$ admits neither a balanced skew partition nor a proper 2-join, and let $K=((A,C,B),a_0\text{-}R_0\text{-}b_0)$ be a strongly maximal staircase in $G$. Then $G$ admits an M-join (proper homogeneous pair); in fact $(A,B)$ is one.
--
--   This is the body of the proof of 13.4. With $A_0$ the left-stars, $B_0$ the right-stars, $N$ the $(A\cup B)$-complete vertices and $H=G\setminus(V(S)\cup A_0\cup B_0\cup N)$, the paper shows: (1) every component of $H$ has its attachments in $V(S)\cup A_0\cup B_0$ either disjoint from $V(S)$, or contained in $V(S)$ and meeting both $A\cup C$ and $B\cup C$; (2) $N\neq\emptyset$, otherwise $G$ admits a proper 2-join; (3) $C$ is empty and no component of $H$ attaches to $V(S)$. Then $(A,B)$ is an M-join, with outside classes $N$, $A_0$, $B_0$ and the rest.
--
--   **Formalization Note.** The conclusion is `SPGT.IsMJoin`; Berge, balanced skew partition and proper 2-join are the mission's `StrongPerfectGraph.Main` definitions, and the staircase, breaker, even-prism and $K_4$-appearance notions are the mission-VI definitions `StrongPerfectGraph.OddPrism.*`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 13, 13.4 and its proof, pp. 152-153 (claims (1)-(3))

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_a3.hex_73.Def_StrongPerfectGraph_OddPrism_IsThreeBreaker

namespace SPGT.S13

theorem staircase_mjoin {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hK4 : ¬ StrongPerfectGraph.OddPrism.AppearsIn StrongPerfectGraph.OddPrism.K4 G)
    (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G)
    (h1 : ¬ StrongPerfectGraph.OddPrism.HasOneBreaker G)
    (h2 : ¬ StrongPerfectGraph.OddPrism.HasTwoBreaker G)
    (h3 : ¬ StrongPerfectGraph.OddPrism.HasThreeBreaker G)
    (hbsp : ¬ StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G)
    (h2j : ¬ StrongPerfectGraph.Main.IsProperTwoJoin G)
    (A C B : Set V) (r : List V)
    (hK : StrongPerfectGraph.OddPrism.IsStronglyMaximalStaircase G A C B r) :
    SPGT.IsMJoin G := by sorry

end SPGT.S13
