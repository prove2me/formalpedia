-- Prove2me | solution 1 for QuantumEpigenetics.T08_waddington_hysteresis_window_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:00:46.696912+00:00
-- url     : https://prove2.me/submissions/3e057b67-af75-4f38-9d3e-e17cdfdf4bef

import Theorems.hex_69.hex_03.Thm_QuantumEpigenetics_sq_sub_eq

open QuantumEpigenetics

theorem solution (d : Int) :
    d * d - 4 * (d - 1) = (d - 2) * (d - 2) := by
  rw [sq_sub_eq]
  have h1 : d * 2 = 2 * d := Int.mul_comm d 2
  rw [h1]
  omega
