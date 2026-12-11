-- Prove2me | solution 2 for OV96.prodList_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:14:48.76099+00:00
-- url     : https://prove2.me/submissions/3576886b-acde-4f5b-93ee-61f1c682d894

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (xs : List Int) (h : allGeOne xs) : 1 ≤ prodList xs := by
  induction xs with
  | nil => simp only [prodList]; omega
  | cons x tl ih =>
    rcases h with ⟨hx, htl⟩
    have hp : 1 ≤ prodList tl := ih htl
    simp only [prodList]
    have h1 : 1 * prodList tl ≤ x * prodList tl :=
      Int.mul_le_mul_of_nonneg_right hx (by omega)
    omega
