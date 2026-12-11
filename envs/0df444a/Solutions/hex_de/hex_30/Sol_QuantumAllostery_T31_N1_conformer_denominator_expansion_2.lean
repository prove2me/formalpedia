-- Prove2me | solution 2 for QuantumAllostery.T31_N1_conformer_denominator_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:20:42.350984+00:00
-- url     : https://prove2.me/submissions/a4ec90f4-6d73-41f8-9e0c-dd91ae394c57

theorem solution (x R al : Int) :
    (1 + R + x) * (1 + al * x) =
    al * (x * x) + (1 + al * (1 + R)) * x + (1 + R) := by
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  have h1 : x * (al * x) = al * (x * x) := by ac_rfl
  have h2 : R * (al * x) = al * R * x := by ac_rfl
  rw [h1, h2]
  omega
