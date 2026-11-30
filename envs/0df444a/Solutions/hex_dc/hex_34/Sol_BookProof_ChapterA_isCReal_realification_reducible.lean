-- Prove2me | solution 1 for BookProof.ChapterA.isCReal_realification_reducible
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T00:27:59.581159+00:00
-- url     : https://prove2.me/submissions/f6297c04-a42f-446a-a4e2-35720ca6ddde

-- Generated from ChapterA1f.lean — solution of BookProof.ChapterA.isCReal_realification_reducible
import Mathlib
import Definitions.hex_1c.hex_50.Def_ChapterA1f
import Theorems.hex_79.hex_3c.Thm_BookProof_ChapterA_realification_reducible_of_conjugation
import Definitions.hex_79.hex_42.Def_ChapterA
import Definitions.hex_3e.hex_64.Def_ChapterA1
open BookProof.ChapterA



open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace
open BookProof.ChapterA.AntiUnitary


attribute [local instance] InnerProductSpace.rclikeToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

set_option maxHeartbeats 1000000 in
theorem solution [Nontrivial V] (M : System ℂ V)
    (h : IsCReal M) : ¬ (rxSystem M).IsIrreducible := by

  obtain ⟨θ, hθ⟩ := h
  exact realification_reducible_of_conjugation M θ hθ
