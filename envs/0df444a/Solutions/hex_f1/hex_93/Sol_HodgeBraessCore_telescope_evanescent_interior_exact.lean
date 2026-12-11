-- Prove2me | solution 1 for HodgeBraessCore.telescope_evanescent_interior_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:57:08.878628+00:00
-- url     : https://prove2.me/submissions/4f43b598-70a9-481e-ab85-0de662421c5a

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution (q : Int) :
    evanescentInteriorLHS q = evanescentInteriorRHS q := by
  dsimp only [evanescentInteriorLHS, evanescentInteriorRHS]
  have h1 : (q * q + 1) * q * (q * q - 1)
      = q * (q * q * (q * q) - 1) := by
    have a1 : (q * q + 1) * q = q * (q * q + 1) := Int.mul_comm _ _
    rw [a1, Int.mul_assoc]
    have a2 : (q * q + 1) * (q * q - 1) = q * q * (q * q) - 1 := by
      simp only [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    rw [a2]
  have h2 : q * (q * q - 1) * (q * q - 1)
      = q * (q * q * (q * q) - 2 * (q * q) + 1) := by
    rw [Int.mul_assoc]
    have a2 : (q * q - 1) * (q * q - 1) = q * q * (q * q) - 2 * (q * q) + 1 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    rw [a2]
  have h3 : q * q * q = q * (q * q) := Int.mul_assoc q q q
  have h4 : (q * q - 2) * q = q * (q * q - 2) := Int.mul_comm _ _
  rw [h1, h2, h3, h4]
  simp only [Int.mul_sub, Int.mul_add, Int.mul_one]
  have h5 : q * (2 * (q * q)) = 2 * (q * (q * q)) := by
    rw [← Int.mul_assoc, Int.mul_comm q 2, Int.mul_assoc]
  rw [h5]
  have h6 : q * 2 = 2 * q := Int.mul_comm q 2
  rw [h6]
  omega
