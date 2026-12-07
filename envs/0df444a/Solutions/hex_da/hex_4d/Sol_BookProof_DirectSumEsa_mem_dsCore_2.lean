-- Prove2me | solution 2 for BookProof.DirectSumEsa.mem_dsCore
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:48:43.737621+00:00
-- url     : https://prove2.me/submissions/0b87bd85-b90e-41ed-a66e-7afc1f8b4de8

-- Generated from ChapterDirectSumEsa.lean — theorem BookProof.DirectSumEsa.mem_dsCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
open BookProof.DirectSumEsa


open scoped ENNReal


open BookProof.FarisLavine

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]
theorem solution {D : ∀ i, Submodule ℂ (G i)} {f : lp G 2} :
    f ∈ dsCore D ↔ {i | (f : ∀ i, G i) i ≠ 0}.Finite ∧ ∀ i, (f : ∀ i, G i) i ∈ D i := by 
  exact Iff.rfl
