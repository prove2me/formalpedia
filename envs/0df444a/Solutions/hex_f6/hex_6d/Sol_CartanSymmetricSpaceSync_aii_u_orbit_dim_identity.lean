-- Prove2me | solution 1 for CartanSymmetricSpaceSync.aii_u_orbit_dim_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:41:31.514599+00:00
-- url     : https://prove2.me/submissions/afef2c0f-efc4-4e72-9a8d-8458d7ee5cc3

theorem solution (d : Int) :
    4 * (d * d) - 3 - (d - 1) * (2 * d - 1) = 2 * (d * d) + 3 * d - 4 ∧
    1 + 8 * (d - 1) + (d - 1) * (2 * d - 3) = 2 * (d * d) + 3 * d - 4 := by
  have h1 : (d - 1) * (2 * d - 1) = 2 * (d * d) - 3 * d + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    have : d * (2 * d) = 2 * (d * d) := by
      rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
    omega
  have h2 : (d - 1) * (2 * d - 3) = 2 * (d * d) - 5 * d + 3 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    have : d * (2 * d) = 2 * (d * d) := by
      rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
    have : d * 3 = 3 * d := Int.mul_comm d 3
    omega
  exact ⟨by omega, by omega⟩
