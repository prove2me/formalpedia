-- Prove2me | solution 1 for DegenerateFlexibleColoring.T16_pade_denominator_strictly_tighter
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:49:57.452633+00:00
-- url     : https://prove2.me/submissions/e32a2139-83af-44d1-bee1-f97923a7dda8

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (M : Nat) (hM : 2 ≤ M) :
    6 * M * (M - 1) < 6 * M * M - 3 * M - 1 := by
  have h1 : 6 * M * (M - 1) = 6 * M * M - 6 * M := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have h2 : 6 * M ≤ 6 * M * M := by
    have : 1 ≤ M := by omega
    have := Nat.mul_le_mul_left (6 * M) this
    omega
  omega
