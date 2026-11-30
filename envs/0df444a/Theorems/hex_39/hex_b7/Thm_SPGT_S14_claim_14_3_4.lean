-- Prove2me | Theorems.hex_39.hex_b7.Thm_SPGT_S14_claim_14_3_4
-- name    : SPGT.S14.claim_14_3_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:02:28.676322+00:00
-- url     : https://prove2.me/theorems/39b771f2-1bac-5aa1-9f98-7b5ea0f9c3e4
-- title:
--   CRST 14.3, claim (4): a component of minor vertices attaching in $A\cup B$ and an anticomponent of major vertices complete to $A\cup B$
-- statement:
--   Let $G\in F_5$ and let $(A,B,C,D)$ be a maximal cube in $G$, forming $K$. A vertex $v\notin V(K)$ is *minor* if its set $X$ of neighbours in $V(K)$ is contained in one of $A\cup B$, $C\cup D$, $A\cup C$, $B\cup D$ with $X\cap(A\cup C)$ complete to $X\cap(B\cup D)$, and *major* if $X$ includes one of $A\cup B$, $C\cup D$, $A\cup D$, $B\cup C$ with $(A\cup D)\setminus X$ anticomplete to $(B\cup C)\setminus X$ (CRST 14.1). Let $Y$ be the set of major vertices and $F$ the set of minor vertices.
--
--   If there are both a component $F_1$ of $G|F$ whose set of attachments in $V(K)$ is contained in $A\cup B$ and an anticomponent $Y_1$ of $Y$ that is complete to $A\cup B$, then $G$ admits a balanced skew partition.
--
--   This is the first assertion of claim (4) in the proof of CRST 14.3: the sets $F_1$, $M=C\cup D\cup(F\setminus F_1)$, $Y_1$ and the set of remaining ($Y_1$-complete) vertices form a loose skew partition, so CRST 4.2 applies. (The second assertion, with $C\cup D$ in place of $A\cup B$, follows by passing to the complement.)
--
--   **Formalization Note.** Components are `IsComponentOf G` of the minor set, anticomponents `IsComponentOf Gᶜ` of the major set; the attachments of $F_1$ are `Attach G A B C D F1`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 160–161, proof of Theorem 14.3, claim (4)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S14

theorem claim_14_3_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (A B C D : Set V) (hK : IsMaximalCube G A B C D) (F1 Y1 : Set V)
    (hF1 : IsComponentOf G
      {v | (v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) ∧ MinorShape G A B C D (Attach G A B C D {v})} F1)
    (hF1a : Attach G A B C D F1 ⊆ A ∪ B)
    (hY1 : IsComponentOf Gᶜ
      {v | (v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) ∧ MajorShape G A B C D (Attach G A B C D {v})} Y1)
    (hc : ∀ y ∈ Y1, ∀ x ∈ A ∪ B, G.Adj y x) :
    AdmitsBalancedSkewPartition G := by sorry

end SPGT.S14
