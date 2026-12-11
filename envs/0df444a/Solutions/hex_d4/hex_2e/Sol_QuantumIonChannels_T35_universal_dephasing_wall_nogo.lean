-- Prove2me | solution 1 for QuantumIonChannels.T35_universal_dephasing_wall_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:23:23.427781+00:00
-- url     : https://prove2.me/submissions/24db8194-37e2-47c4-989e-01905ed51235

import Theorems.hex_d7.hex_ea.Thm_QuantumIonChannels_T34_uniform_in_drive_bendixson_dulac_bound
import Theorems.hex_5a.hex_be.Thm_QuantumIonChannels_sq_nonneg

open QuantumIonChannels

theorem solution (A y E Kn Kd : Int) (hA : A ≥ 1) (hy : y ≥ 1) (_hKd : Kd ≥ 1)
    (hwall : 256 * (A * A) * (Kn * Kn) ≥ (27 * (A * A) + 4 * (E * E)) * (Kd * Kd)) :
    27 * A * (y * y) * (A * A + A * y + E * E) * (Kd * Kd)
    ≤ 256 * (A * A) * ((A + y) * (A + y) * (A + y)) * (Kn * Kn) := by
  have h34 := T34_uniform_in_drive_bendixson_dulac_bound A y E hA hy
  have hKd2 : Kd * Kd ≥ 0 := sq_nonneg Kd
  have hcube : (A + y) * (A + y) * (A + y) ≥ 0 :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hstep1 := Int.mul_le_mul_of_nonneg_right h34 hKd2
  have hstep2 := Int.mul_le_mul_of_nonneg_left hwall hcube
  have hrhs : ((A + y) * (A + y) * (A + y)) * (256 * (A * A) * (Kn * Kn))
      = 256 * (A * A) * ((A + y) * (A + y) * (A + y)) * (Kn * Kn) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hmid : ((A + y) * (A + y) * (A + y)) * (27 * (A * A) + 4 * (E * E)) * (Kd * Kd)
      = ((A + y) * (A + y) * (A + y)) * ((27 * (A * A) + 4 * (E * E)) * (Kd * Kd)) :=
    Int.mul_assoc _ _ _
  rw [hmid] at hstep1
  rw [hrhs] at hstep2
  exact Int.le_trans hstep1 hstep2
