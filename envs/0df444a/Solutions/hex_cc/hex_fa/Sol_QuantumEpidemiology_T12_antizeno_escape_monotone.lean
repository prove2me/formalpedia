-- Prove2me | solution 1 for QuantumEpidemiology.T12_antizeno_escape_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:23:35.112631+00:00
-- url     : https://prove2.me/submissions/0ad675f1-3d21-4984-8abb-8d44f15a8496

import Theorems.hex_4a.hex_ba.Thm_QuantumEpidemiology_mul_pos_int

open QuantumEpidemiology

theorem solution (bs g gp1 gp2 : Int)
    (hbs : 0 < bs) (hg : 0 < g) (hinc : gp1 < gp2) :
    bs * gp1 * (g + gp2) < bs * gp2 * (g + gp1) := by
  have hdiff : gp2 * (g + gp1) - gp1 * (g + gp2) = g * (gp2 - gp1) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_sub]
    have c1 : gp2 * gp1 = gp1 * gp2 := Int.mul_comm gp2 gp1
    have c2 : gp2 * g = g * gp2 := Int.mul_comm gp2 g
    have c3 : gp1 * g = g * gp1 := Int.mul_comm gp1 g
    omega
  have hp : 0 < bs * (gp2 * (g + gp1) - gp1 * (g + gp2)) := by
    rw [hdiff]; exact mul_pos_int hbs (mul_pos_int hg (by omega))
  rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc] at hp
  omega
