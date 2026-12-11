-- Prove2me | solution 1 for QuantumEcology.T03_excess_species_at_least_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:13:42.105829+00:00
-- url     : https://prove2.me/submissions/87ac5bae-6e17-4d66-b624-b4517f58fd32

import Theorems.hex_ac.hex_be.Thm_QuantumEcology_T01_quadratic_gause_separation

open QuantumEcology

theorem solution (d : Int) (hd : d ≥ 2) :
    d * d - d ≥ 2 := by
  have h := T01_quadratic_gause_separation d hd
  have h1 : d - 1 ≥ 1 := by omega
  have hmul : d * (d - 1) ≥ 2 := by
    have := Int.mul_le_mul hd h1 (by decide : (0 : Int) ≤ 1) (by omega)
    omega
  rw [Int.mul_sub, Int.mul_one] at hmul
  omega
