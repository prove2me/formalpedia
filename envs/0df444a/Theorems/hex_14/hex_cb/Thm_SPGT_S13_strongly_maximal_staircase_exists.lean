-- Prove2me | Theorems.hex_14.hex_cb.Thm_SPGT_S13_strongly_maximal_staircase_exists
-- name    : SPGT.S13.strongly_maximal_staircase_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:52.815168+00:00
-- url     : https://prove2.me/theorems/14cb61a7-3df0-5e51-8937-008487f091a8
-- title:
--   A long odd prism yields a strongly maximal staircase in $G$ or in $\overline G$
-- statement:
--   Let $G$ be a finite graph containing a long odd prism. Then there is a strongly maximal staircase either in $G$ or in its complement $\overline G$.
--
--   Recall that a staircase $K=((A,C,B),a_0\text{-}R_0\text{-}b_0)$ consists of a step-connected strip $(A,C,B)$ and a banister $a_0\text{-}R_0\text{-}b_0$ of length at least $3$; it is maximal if there is no staircase $((A',C',B'),R_0')$ with $A\subseteq A'$, $B\subseteq B'$, $C\subseteq C'$ and $V(S)\subsetneq V(S')$, and strongly maximal if in addition either $C\neq\emptyset$ or there is no staircase $(S',R')$ in $\overline G$ with $V(S)\subsetneq V(S')$.
--
--   The paper uses this in the proof of 13.4: a long odd prism with paths $R_0,R_1,R_2$, where $R_0$ has length $\ge 3$, gives the staircase $((\{a_1,a_2\},R_1^*\cup R_2^*,\{b_1,b_2\}),a_0\text{-}R_0\text{-}b_0)$; a staircase in $G$ or $\overline G$ with $|V(S)|$ maximum is strongly maximal.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 13, proof of 13.4, p. 152 ('it contains a staircase; and therefore (possibly by replacement of G by its complement) there is a strongly maximal staircase'); definitions p. 133 and p. 140

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase

namespace SPGT.S13

theorem strongly_maximal_staircase_exists {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hP : SPGT.ContainsLongOddPrism G) :
    (∃ (A C B : Set V) (r : List V),
        StrongPerfectGraph.OddPrism.IsStronglyMaximalStaircase G A C B r) ∨
      ∃ (A C B : Set V) (r : List V),
        StrongPerfectGraph.OddPrism.IsStronglyMaximalStaircase Gᶜ A C B r := by sorry

end SPGT.S13
