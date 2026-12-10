-- Prove2me | solution 1 for Kozyakin2026.example_bounded
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:28:36.613505+00:00
-- url     : https://prove2.me/submissions/225466a0-c559-4e34-9e13-99c62843e63a

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib
open Kozyakin2026

theorem solution :
    Cond1 ({!![(2 : ℝ)]} : Set (Matrix (Fin 1) (Fin 1) ℝ)) {!![(1 / 2 : ℝ)]}
      (fun X => ‖X 0 0‖) ∧
    Cond2 ({!![(2 : ℝ)]} : Set (Matrix (Fin 1) (Fin 1) ℝ)) {!![(1 / 2 : ℝ)]}
      (fun X => ‖X 0 0‖) := by
  have key : ∀ A : ℕ → Matrix (Fin 1) (Fin 1) ℝ, (∀ i, A i ∈ ({!![(2 : ℝ)]} : Set _)) →
      ∀ n, segProd A (fun _ => !![(1 / 2 : ℝ)]) 0 n = 1 := by
    intro A hA n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [segProd, ih, Matrix.mul_one]
      have := hA (0 + n); simp only [Set.mem_singleton_iff] at this
      rw [this]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  refine ⟨fun A hA => ⟨fun _ => !![(1 / 2 : ℝ)], fun _ => rfl, 1, fun n => ?_⟩,
    ⟨1, fun A hA => ⟨fun _ => !![(1 / 2 : ℝ)], fun _ => rfl, fun n => ?_⟩⟩⟩
  · rw [key A hA]; simp
  · rw [key A hA]; simp


