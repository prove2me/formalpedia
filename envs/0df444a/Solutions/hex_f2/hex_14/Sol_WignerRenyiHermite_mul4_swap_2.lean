-- Prove2me | solution 2 for WignerRenyiHermite.mul4_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:25:43.432294+00:00
-- url     : https://prove2.me/submissions/b394eb65-6f47-4c4a-8ae6-0374db13645e

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (a b c d : Int) : a * c * (b * d) = a * b * (c * d) := by
  calc
    a * c * (b * d) = a * (c * (b * d)) := Int.mul_assoc a c (b * d)
    _ = a * ((c * b) * d) := by rw [← Int.mul_assoc c b d]
    _ = a * ((b * c) * d) := by rw [Int.mul_comm c b]
    _ = a * (b * (c * d)) := by rw [Int.mul_assoc b c d]
    _ = (a * b) * (c * d) := by rw [← Int.mul_assoc a b (c * d)]
