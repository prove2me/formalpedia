-- Prove2me | solution 1 for QuantumEpidemiology.T10_constructive_dephasing_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:23:01.120603+00:00
-- url     : https://prove2.me/submissions/fbd1aa80-f6ef-49bf-ad21-4fb9fe9b8d56

import Theorems.hex_4a.hex_ba.Thm_QuantumEpidemiology_mul_pos_int

open QuantumEpidemiology

theorem solution (bs d g gp1 gp2 : Int)
    (hbs : 0 < bs) (hd : 2 ≤ d) (hg : 0 < g) (_hgp1 : 0 ≤ gp1) (hinc : gp1 < gp2) :
    bs * (d * g + gp2) * (g + gp1) < bs * (d * g + gp1) * (g + gp2) := by
  have hdiff : (d * g + gp1) * (g + gp2) - (d * g + gp2) * (g + gp1) = (d - 1) * g * (gp2 - gp1) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul]
    have c1 : gp1 * gp2 = gp2 * gp1 := Int.mul_comm gp1 gp2
    have c2 : d * g * gp2 = d * g * gp2 := rfl
    have c3 : g * gp2 = gp2 * g := Int.mul_comm g gp2
    have c4 : g * gp1 = gp1 * g := Int.mul_comm g gp1
    omega
  have hp1 : 0 < (d - 1) * g := mul_pos_int (by omega) hg
  have hp2 : 0 < (d - 1) * g * (gp2 - gp1) := mul_pos_int hp1 (by omega)
  have hp3 : 0 < bs * ((d * g + gp1) * (g + gp2) - (d * g + gp2) * (g + gp1)) := by
    rw [hdiff]; exact mul_pos_int hbs hp2
  rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc] at hp3
  omega
