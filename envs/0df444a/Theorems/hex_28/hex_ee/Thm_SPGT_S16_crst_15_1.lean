-- Prove2me | Theorems.hex_28.hex_ee.Thm_SPGT_S16_crst_15_1
-- name    : SPGT.S16.crst_15_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:20:58.873444+00:00
-- url     : https://prove2.me/theorems/28eed849-3084-58f6-bedc-5e5ba31eb9c1
-- title:
--   CRST 15.1: a skew partition in $\mathcal F_6$ yields a balanced one
-- statement:
--   Let $G$ be a graph in the class $\mathcal F_6$, that is, $G$ is Berge, $K_4$ appears neither in $G$ nor in its complement $\overline G$, neither $G$ nor $\overline G$ contains a long prism, and $G$ contains no double diamond.
--
--   A **skew partition** of $G$ is a partition $(A,B)$ of $V(G)$ such that $G|A$ is not connected and $\overline G|B$ is not connected. It is **balanced** if every induced path of length at least $2$ with both ends in $B$ and interior in $A$ has even length, and every antipath of length at least $2$ with both ends in $A$ and interior in $B$ has even length.
--
--   **Theorem (CRST 15.1).** If $G \in \mathcal F_6$ admits a skew partition, then $G$ admits a balanced skew partition.
--
--   This is essentially Chvátal's skew partition conjecture for $\mathcal F_6$; it is used in 15.2 to show that the common neighbours of an anticonnected set leave a connected remainder, which in turn drives the proof of 16.3 on odd wheels.
--
--   **Formalization Note.** $\mathcal F_6$ is the predicate `SPGT.F6`; skew partitions and balanced skew partitions are the mission's `IsSkewPartition` and `AdmitsBalancedSkewPartition`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 15, statement 15.1, p. 162

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S16

theorem crst_15_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : F6 G)
    (A B : Set V) (hAB : IsSkewPartition G A B) : AdmitsBalancedSkewPartition G := by sorry

end SPGT.S16
