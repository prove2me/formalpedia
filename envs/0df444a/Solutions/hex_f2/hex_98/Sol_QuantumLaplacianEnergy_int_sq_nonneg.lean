-- Prove2me | solution 1 for QuantumLaplacianEnergy.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:55:27.654746+00:00
-- url     : https://prove2.me/submissions/7fc110cc-3ad6-4cbb-ac79-0c0ec262a6df

import Definitions.hex_d5.hex_06.Def_QuantumLaplacianEnergyCore_8DDSZ5

open QuantumLaplacianEnergy QuantumLaplacianEnergy.ZGauss

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at hmul
    exact hmul
