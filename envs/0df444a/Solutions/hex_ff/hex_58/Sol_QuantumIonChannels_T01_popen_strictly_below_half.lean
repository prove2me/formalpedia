-- Prove2me | solution 1 for QuantumIonChannels.T01_popen_strictly_below_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:14:23.905716+00:00
-- url     : https://prove2.me/submissions/7b5a2710-2863-440a-ad7f-4849b967a511

import Theorems.hex_5a.hex_be.Thm_QuantumIonChannels_sq_nonneg

open QuantumIonChannels

theorem solution (A y V : Int) (hA : A ≥ 1) (_hy : y ≥ 1) :
    A * y < A * A + A * y + V * V := by
  have h1 : A * A ≥ 1 := by
    have := Int.mul_le_mul hA hA (by decide : (0 : Int) ≤ 1) (by omega)
    omega
  have h2 : V * V ≥ 0 := sq_nonneg V
  omega
