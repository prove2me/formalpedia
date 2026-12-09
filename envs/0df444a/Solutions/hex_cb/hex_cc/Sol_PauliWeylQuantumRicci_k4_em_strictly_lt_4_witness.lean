-- Prove2me | solution 1 for PauliWeylQuantumRicci.k4_em_strictly_lt_4_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:16:11.155475+00:00
-- url     : https://prove2.me/submissions/1a4b3bcb-b21f-4fde-83e3-b306e07a4725

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (p q : Int) (hpq : q ≤ p) (hq : 0 < q) :
    q * q ≤ 3 * p * p + 6 * p * q - 8 * q * q := by
  have h1 : q * q ≤ p * q := Int.mul_le_mul_of_nonneg_right hpq (by omega)
  have h2 : q * q ≤ p * p := Int.mul_le_mul hpq hpq (by omega) (by omega)
  grind
