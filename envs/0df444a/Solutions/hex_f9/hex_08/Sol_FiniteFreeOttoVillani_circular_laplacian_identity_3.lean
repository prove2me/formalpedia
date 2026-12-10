-- Prove2me | solution 1 for FiniteFreeOttoVillani.circular_laplacian_identity_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:58:55.833991+00:00
-- url     : https://prove2.me/submissions/7a7d0c54-925b-43aa-a5d0-f893c2eb64d2

theorem solution (v1 v2 v3 : Int) :
    (v1 - v2) * (v1 - v2) + (v1 - v3) * (v1 - v3) + (v2 - v3) * (v2 - v3)
      = 3 * (v1 * v1 + v2 * v2 + v3 * v3) - (v1 + v2 + v3) * (v1 + v2 + v3) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  have h1 : v2 * v1 = v1 * v2 := Int.mul_comm v2 v1
  have h2 : v3 * v1 = v1 * v3 := Int.mul_comm v3 v1
  have h3 : v3 * v2 = v2 * v3 := Int.mul_comm v3 v2
  rw [h1, h2, h3]
  omega
