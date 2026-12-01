-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.eval_comp
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:34:41.91778+00:00
-- url     : https://prove2.me/submissions/165f151f-97c5-464b-8e45-9aee78248aa8

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (f : BinaryQuadForm)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x y : ℤ) :
    (f.comp γ).eval x y =
      f.eval ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * x + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * y)
             ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * x + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * y) := by
  simp only [BinaryQuadForm.eval, BinaryQuadForm.comp]; ring
