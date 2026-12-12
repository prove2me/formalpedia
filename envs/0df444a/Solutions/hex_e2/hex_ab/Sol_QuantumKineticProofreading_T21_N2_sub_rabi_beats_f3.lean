-- Prove2me | solution 1 for QuantumKineticProofreading.T21_N2_sub_rabi_beats_f3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:40:56.687837+00:00
-- url     : https://prove2.me/submissions/47e977f7-bfd2-4d80-a0dd-c091d0fd9250

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_14.hex_be.Thm_QuantumKineticProofreading_T20_N2_coherent_hopfield_factorization
import Theorems.hex_6c.hex_b3.Thm_QuantumKineticProofreading_int_mul_nonneg
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos
import Theorems.hex_18.hex_d5.Thm_QuantumKineticProofreading_int_sq_nonneg

open QuantumKineticProofreading

theorem solution (p q Om g : Int)
    (hp : 0 < p) (hq : p < q) (hg : 0 < g) (hrabi : 4 * (Om * Om) * p < q * (g * g)) :
    (p * p) * (q * q) * (2 * (Om * Om) + g * g) * (8 * (Om * Om) + g * g) * (q * q) <
    (q * q) * (2 * (Om * Om) * (p * p) + (q * q) * (g * g)) *
      (8 * (Om * Om) * (p * p) + (q * q) * (g * g)) := by
  have hfac := T20_N2_coherent_hopfield_factorization p q Om g
  have hqpos : 0 < q := by omega
  have hq2 : 0 < q * q := int_mul_pos hqpos hqpos
  have hqp : 0 < q - p := by omega
  have hqpp : 0 < q + p := by omega
  have hgap : 0 < q * (g * g) - 4 * (Om * Om) * p := by omega
  have hsum : 0 < q * (g * g) + 4 * (Om * Om) * p := by
    have a1 : 0 < q * (g * g) := int_mul_pos hqpos (int_mul_pos hg hg)
    have a2 : 0 ≤ 4 * (Om * Om) * p := int_mul_nonneg (int_mul_nonneg (by omega) (int_sq_nonneg Om)) (by omega)
    omega
  have hpos : 0 < (q * q) * ((q - p) * (q + p)) *
      (q * (g * g) - 4 * (Om * Om) * p) * (q * (g * g) + 4 * (Om * Om) * p) :=
    int_mul_pos (int_mul_pos (int_mul_pos hq2 (int_mul_pos hqp hqpp)) hgap) hsum
  omega
