-- Prove2me | solution 1 for QuantumDivergenceSynchronization.c5_mode3_det_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:46:14.323114+00:00
-- url     : https://prove2.me/submissions/41e516d5-a1cd-4b9c-8c0c-33a0bf0b71a2

import Theorems.hex_6f.hex_54.Thm_QuantumDivergenceSynchronization_mul_nonneg_of_nonneg
import Theorems.hex_26.hex_c4.Thm_QuantumDivergenceSynchronization_mul_pos_of_pos
import Theorems.hex_1c.hex_6b.Thm_QuantumDivergenceSynchronization_sq_nonneg

open QuantumDivergenceSynchronization

theorem solution (A B D : Int)
    (hA : 0 < A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hMonge : 2 * B < A + D) (hBD : 0 < B + D) :
    0 < 2 * (2 * B * (A + D) + 5 * (A * D)) - 3 * (B * B) := by
  have hid : 2 * (2 * B * (A + D) + 5 * (A * D)) - 3 * (B * B)
      = 4 * (B * (A + D - 2 * B)) + 5 * (B * B) + 10 * (A * D) := by
    simp only [Int.mul_add, Int.mul_sub]
    have h1 : 2 * (2 * B * A) = 4 * (B * A) := by
      rw [Int.mul_assoc 2 B A, ← Int.mul_assoc 2 2 (B * A)]
      rfl
    have h2 : 2 * (2 * B * D) = 4 * (B * D) := by
      rw [Int.mul_assoc 2 B D, ← Int.mul_assoc 2 2 (B * D)]
      rfl
    have h3 : B * (2 * B) = 2 * (B * B) := by
      rw [← Int.mul_assoc, Int.mul_comm B 2, Int.mul_assoc]
    rw [h1, h2, h3]
    omega
  rw [hid]
  have h1 : 0 ≤ B * (A + D - 2 * B) := mul_nonneg_of_nonneg B (A + D - 2 * B) hB (by omega)
  have h2 : 0 ≤ B * B := sq_nonneg B
  have h3 : 0 ≤ A * D := mul_nonneg_of_nonneg A D (by omega) hD
  by_cases hBz : B = 0
  · subst hBz
    have hDp : 0 < D := by omega
    have hAD : 0 < A * D := mul_pos_of_pos A D hA hDp
    omega
  · have hBp : 0 < B := by omega
    have hBB : 0 < B * B := mul_pos_of_pos B B hBp hBp
    omega
