-- Prove2me | solution 2 for BookProof.ChapterH7.generatedState_eq_generationOperator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:17:12.589097+00:00
-- url     : https://prove2.me/submissions/c7cc72af-d7cf-4d7b-889e-adf954aac04c

-- Generated from ChapterH7.lean — theorem BookProof.ChapterH7.generatedState_eq_generationOperator
import Definitions.hex_99.hex_7d.Def_ChapterH4
import Mathlib
import Definitions.hex_57.hex_20.Def_ChapterH7
import Definitions.hex_48.hex_aa.Def_ChapterH6
open BookProof.ChapterH6
open BookProof.ChapterH7


noncomputable section

open BookProof.ChapterH4 BookProof.ChapterH6

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {m : ℕ}
theorem solution (A : Matrix (Fin m) (Fin m) ℂ) (t : ℝ)
    (psi0 : Fin m → ℂ) :
    generatedState A (t : ℂ) psi0 = (generationOperator A t).mulVec psi0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
