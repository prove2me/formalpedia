-- Prove2me | solution 1 for F137IGraphCompanionCore.gp_n2_signless_cubic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:12:12.186377+00:00
-- url     : https://prove2.me/submissions/f8dcba61-8c56-4df3-848a-439c1fcf4bb3

theorem solution (z : Int) :
    (3 + z) * (3 + (z * z - 2)) - 1 = z * (z * z) + 3 * (z * z) + z + 2 := by
  have h1 : 3 + (z * z - 2) = z * z + 1 := by omega
  have h2 : (3 + z) * (z * z + 1) = 3 * (z * z + 1) + z * (z * z + 1) := Int.add_mul 3 z (z * z + 1)
  have h3 : 3 * (z * z + 1) = 3 * (z * z) + 3 := by rw [Int.mul_add]; rfl
  have h4 : z * (z * z + 1) = z * (z * z) + z := by rw [Int.mul_add, Int.mul_one]
  rw [h1, h2, h3, h4]
  omega
