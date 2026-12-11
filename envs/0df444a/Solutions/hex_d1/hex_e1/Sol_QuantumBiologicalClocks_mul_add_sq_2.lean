-- Prove2me | solution 2 for QuantumBiologicalClocks.mul_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:11:51.126755+00:00
-- url     : https://prove2.me/submissions/e79a2bf2-518f-4683-a13b-0072253ae433

theorem solution (x y : Int) :
    (x + y) * (x + y) = x * x + 2 * x * y + y * y := by
  have h1 : (x + y) * (x + y) = x * (x + y) + y * (x + y) := Int.add_mul x y (x + y)
  have h2 : x * (x + y) = x * x + x * y := Int.mul_add x x y
  have h3 : y * (x + y) = y * x + y * y := Int.mul_add y x y
  have h4 : y * x = x * y := Int.mul_comm y x
  have h5 : 2 * x * y = x * y + x * y := by
    have : 2 * x = x + x := by omega
    rw [this, Int.add_mul]
  omega
