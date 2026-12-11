-- Prove2me | solution 1 for BarbaEhlichWojtas.mul4_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:49:20.401672+00:00
-- url     : https://prove2.me/submissions/1fa1fcec-9092-4f1c-88f3-08fbb916960c

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (a b c d : Int) : a * c * (b * d) = a * b * (c * d) := by
  calc
    a * c * (b * d) = a * (c * (b * d)) := Int.mul_assoc a c (b * d)
    _ = a * ((c * b) * d) := by rw [← Int.mul_assoc c b d]
    _ = a * ((b * c) * d) := by rw [Int.mul_comm c b]
    _ = a * (b * (c * d)) := by rw [Int.mul_assoc b c d]
    _ = (a * b) * (c * d) := by rw [← Int.mul_assoc a b (c * d)]
