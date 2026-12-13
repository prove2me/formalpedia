-- Prove2me | solution 1 for MindUpload.ElectrodeRoutes.exactFourElectrodeAmbiguity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T03:03:36.161027+00:00
-- url     : https://prove2.me/submissions/37efceaa-c5df-4238-8f72-58fed4809aae

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith


def edge (x : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![x 0-x 1, x 0-x 2, x 2-x 1, x 0-x 3, x 3-x 1]

def compatible (e : ℝ) (r : Fin 5 → ℝ) (x : Fin 4 → ℝ) : Prop :=
  ∃ j : Fin 5, ∀ i : Fin 5, i ≠ j → |edge x i - r i| ≤ e

theorem solution (e B : ℝ) (he : 0 ≤ e) :
    (∀ (r : Fin 5 → ℝ) (x y : Fin 4 → ℝ),
      compatible e r x → compatible e r y →
      |(x 0-x 1)-(y 0-y 1)| ≤ B) ↔ 4*e ≤ B := by
  constructor
  · intro h
    have key := h ![-2*e,0,0,e,e] ![2*e,0,e,e] ![0,2*e,e,3*e]
      ⟨0, by intro i hi; fin_cases i <;> simp [edge, abs_le] at hi ⊢ <;> first | (constructor <;> linarith) | linarith⟩
      ⟨3, by intro i hi; fin_cases i <;> simp [edge, abs_le] at hi ⊢ <;> first | (constructor <;> linarith) | linarith⟩
    have h4 : |(2*e-0)-(0-2*e)| = 4*e := by rw [abs_of_nonneg] <;> linarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.cons_val_three] at key
    linarith
  · rintro hB r x y ⟨j, hj⟩ ⟨k, hk⟩
    have a0 := hj 0; have a1 := hj 1; have a2 := hj 2; have a3 := hj 3; have a4 := hj 4
    have b0 := hk 0; have b1 := hk 1; have b2 := hk 2; have b3 := hk 3; have b4 := hk 4
    clear hj hk
    rw [abs_le]
    fin_cases j <;> fin_cases k <;> simp [edge, abs_le] at a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 <;>
      constructor <;> linarith


