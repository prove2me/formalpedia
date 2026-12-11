-- Prove2me | solution 2 for QuantumEnzymeCatalysis.T21_catalytic_bursting_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:04:43.082993+00:00
-- url     : https://prove2.me/submissions/ec08b081-81c7-4e6f-81c4-47cbff0bf0e3

theorem solution (s k A d y : Int) :
    ((s + k) * (A * A * (A + 2) + (A - 2) * (d * d)) + A * (A * A + A * y + d * d) < 0) ↔
    (A * (A * A + A * y + d * d) < (s + k) * ((2 - A) * (d * d) - A * A * (A + 2))) := by
  have h1 : (A - 2) * (d * d) = -((2 - A) * (d * d)) := by rw [← Int.neg_mul]; congr 1; omega
  have h2 : (s + k) * (A * A * (A + 2) + (A - 2) * (d * d)) =
            -((s + k) * ((2 - A) * (d * d) - A * A * (A + 2))) := by
    rw [← Int.mul_neg]; congr 1; rw [h1]; omega
  rw [h2]; constructor <;> intro h <;> omega
