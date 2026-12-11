-- Prove2me | solution 1 for QuantumIonChannels.T34_uniform_in_drive_bendixson_dulac_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:23:06.73518+00:00
-- url     : https://prove2.me/submissions/6535e6c1-d99d-4b56-8613-bc7b811b9b4b

import Theorems.hex_30.hex_2c.Thm_QuantumIonChannels_T16_power_broadening_inequality
import Theorems.hex_5a.hex_be.Thm_QuantumIonChannels_sq_nonneg

open QuantumIonChannels

theorem solution (A y E : Int) (hA : A ≥ 1) (hy : y ≥ 1) :
    27 * A * (y * y) * (A * A + A * y + E * E)
    ≤ ((A + y) * (A + y) * (A + y)) * (27 * (A * A) + 4 * (E * E)) := by
  have hE2 : E * E ≥ 0 := sq_nonneg E
  have hy_le : y ≤ A + y := by omega
  have hy2_le : y * y ≤ (A + y) * (A + y) :=
    Int.mul_le_mul hy_le hy_le (by omega) (by omega)
  have hA2 : A * A ≥ 0 := sq_nonneg A
  have hterm1 : 27 * (A * A) * (y * y) * (A + y) ≤ 27 * (A * A) * ((A + y) * (A + y) * (A + y)) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hy2_le (by omega : 27 * (A * A) ≥ 0)
    have hmul2 := Int.mul_le_mul_of_nonneg_right hmul (by omega : A + y ≥ 0)
    rw [Int.mul_assoc (27 * (A * A)) ((A + y) * (A + y)) (A + y)] at hmul2
    exact hmul2
  have h16 := T16_power_broadening_inequality A y (by omega) (by omega)
  have hterm2 : 27 * A * (y * y) * (E * E) ≤ 4 * ((A + y) * (A + y) * (A + y)) * (E * E) :=
    Int.mul_le_mul_of_nonneg_right h16 hE2
  have hlhs : 27 * A * (y * y) * (A * A + A * y + E * E)
      = 27 * (A * A) * (y * y) * (A + y) + 27 * A * (y * y) * (E * E) := by
    rw [Int.mul_add]
    congr 1
    have hfac : A * A + A * y = A * (A + y) := by rw [Int.mul_add]
    rw [hfac]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hrhs : ((A + y) * (A + y) * (A + y)) * (27 * (A * A) + 4 * (E * E))
      = 27 * (A * A) * ((A + y) * (A + y) * (A + y)) + 4 * ((A + y) * (A + y) * (A + y)) * (E * E) := by
    rw [Int.mul_add]
    congr 1
    · exact Int.mul_comm _ _
    · simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hlhs, hrhs]
  omega
