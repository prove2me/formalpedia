-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.disc_comp
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:34:39.690439+00:00
-- url     : https://prove2.me/submissions/dca0f72e-b5cb-4f0d-b014-a03e2e083312

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (f : BinaryQuadForm)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (f.comp γ).disc = f.disc := by
  have h := γ.2
  rw [Matrix.det_fin_two] at h
  simp only [BinaryQuadForm.disc, BinaryQuadForm.comp]
  have : (f.b ^ 2 - 4 * f.a * f.c) * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 - (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ^ 2 = f.b ^ 2 - 4 * f.a * f.c := by rw [h]; ring
  rw [← this]; ring
