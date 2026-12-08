-- Prove2me | solution 3 for BookProof.ChapterH7.generatedState_eq_generationOperator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:59:31.489685+00:00
-- url     : https://prove2.me/submissions/418f41a4-57ce-4ad7-9529-4cfbe325750e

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold psi0; try unfold generationOperator; try unfold mulVec; first | rfl | omega | ring | norm_num | simp_all | grind)
