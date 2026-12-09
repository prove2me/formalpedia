-- Prove2me | solution 1 for PauliWeylQuantumRicci.k4_Lu2_pos_on_unit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:15:03.15315+00:00
-- url     : https://prove2.me/submissions/b0cf5c46-af57-45e6-bfea-97bcbf7b85f9

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (p q : Int) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) :
    4 * (q * q) ≤ 15 * q * q - 8 * p * q - 3 * p * p := by
  have h1 : p * q ≤ q * q := Int.mul_le_mul_of_nonneg_right hpq (by omega)
  have h2 : p * p ≤ q * q := Int.mul_le_mul hpq hpq hp (by omega)
  grind
