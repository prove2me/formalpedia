-- Prove2me | Theorems.hex_36.hex_e3.Thm_SPGT_S13_lemma_13_2
-- name    : SPGT.S13.lemma_13_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:02:53.186469+00:00
-- url     : https://prove2.me/theorems/36e3d14a-10e3-541d-a03e-0e0e33fb6ea9
-- title:
--   CRST 13.2: every member of a right-sequence is adjacent to $a_0$
-- statement:
--   Let $G$ be a Berge graph with no appearance of $K_4$, no even prism, no 1-breaker and no 2-breaker. Let $K=((A,C,B),a_0\text{-}R_0\text{-}b_0)$ be a strongly maximal staircase in $G$, and let $x_1,\dots,x_t$ be a right-sequence. Then $x_1,\dots,x_t$ are all adjacent to $a_0$.
--
--   This is the key input for 13.3: for a maximal right-sequence $X$ grown from a 3-breaker vertex, the set of $(A\cup X)$-complete vertices contains $a_0$, which yields the cutset of a balanced skew partition.
--
--   **Formalization Note.** Right-sequences are the definition `SPGT.IsRightSequence` in `SPGT_OddPrism`.  Strips, steps, banisters, staircases, stars, vertex types and breakers are the mission-VI definitions `StrongPerfectGraph.OddPrism.*`; paths are induced paths listed as Lean lists, and an antipath is an induced path of the complement.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 13, 13.2, p. 148

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_75.hex_84.Def_SPGT_OddPrism

namespace SPGT.S13

open StrongPerfectGraph.OddPrism

theorem lemma_13_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G) (h2 : ¬ HasTwoBreaker G)
    (A C B : Set V) (r₀ : List V) (hK : IsStronglyMaximalStaircase G A C B r₀)
    (a₀ : V) (ha₀ : r₀.head? = some a₀)
    (xs : List V) (hxs : SPGT.IsRightSequence G A C B xs) :
    ∀ x ∈ xs, G.Adj x a₀ := by sorry

end SPGT.S13
