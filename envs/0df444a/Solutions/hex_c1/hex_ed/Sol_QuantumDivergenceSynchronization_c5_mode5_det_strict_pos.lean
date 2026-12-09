-- Prove2me | solution 1 for QuantumDivergenceSynchronization.c5_mode5_det_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:46:36.562463+00:00
-- url     : https://prove2.me/submissions/1c4c4bab-c319-4fab-947a-9ae9139d9066

import Theorems.hex_6f.hex_54.Thm_QuantumDivergenceSynchronization_mul_nonneg_of_nonneg
import Theorems.hex_26.hex_c4.Thm_QuantumDivergenceSynchronization_mul_pos_of_pos

open QuantumDivergenceSynchronization

theorem solution (A B D : Int)
    (hA : 0 < A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hBD : 0 < B + D) :
    0 < 6 * (B * (A + D)) + 26 * (A * D) + B * B := by
  have h1 : 0 ≤ B * (A + D) := mul_nonneg_of_nonneg B (A + D) hB (by omega)
  have h2 : 0 ≤ A * D := mul_nonneg_of_nonneg A D (by omega) hD
  by_cases hBz : B = 0
  · subst hBz
    have hDp : 0 < D := by omega
    have hAD : 0 < A * D := mul_pos_of_pos A D hA hDp
    omega
  · have hBp : 0 < B := by omega
    have hBB : 0 < B * B := mul_pos_of_pos B B hBp hBp
    omega
