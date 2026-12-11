-- Prove2me | solution 1 for CondExpCurvatureJump.bell_attainment_g1_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:30:17.133727+00:00
-- url     : https://prove2.me/submissions/115ca9fa-7ab6-4aae-ab80-00f8158a582d

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (d : Int) (hd : 2 ≤ d) :
    0 < 2 * d * d * (d - 1) := by
  have h1 : 0 < 2 * d := by omega
  have h2 : 0 < d * (d - 1) := Int.mul_pos (by omega) (by omega)
  have heq : 2 * d * d * (d - 1) = (2 * d) * (d * (d - 1)) := by grind
  rw [heq]
  exact Int.mul_pos h1 h2
