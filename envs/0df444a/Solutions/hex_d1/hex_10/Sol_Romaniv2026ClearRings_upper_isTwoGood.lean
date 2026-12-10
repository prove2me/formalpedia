-- Prove2me | solution 1 for Romaniv2026ClearRings.upper_isTwoGood
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:52:38.678207+00:00
-- url     : https://prove2.me/submissions/8e779824-e4a9-4b65-8368-c6a2f6378e2a

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings
open Matrix

theorem solution {R : Type} [Ring R] (c y : R) :
    IsTwoGood (!![c, y; 0, 1] : Matrix (Fin 2) (Fin 2) R) := by
  have hU : ∀ (a b d e f g : R), a * f + b * g = 1 → 0 = 0 → True := fun _ _ _ _ _ _ _ _ => trivial
  -- upper unitriangular
  have up : ∀ t : R, IsUnit (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) R) := fun t =>
    ⟨⟨!![1, t; 0, 1], !![1, -t; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩, rfl⟩
  have lo : IsUnit (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) R) :=
    ⟨⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩, rfl⟩
  have J : IsUnit (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) R) :=
    ⟨⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩, rfl⟩
  refine ⟨!![1, y - 1; 0, 1] * !![1, 0; 1, 1], !![1, y - c; 0, 1] * !![0, 1; -1, 0], (up _).mul lo, (up _).mul J, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> noncomm_ring
