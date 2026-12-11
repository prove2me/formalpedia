-- Prove2me | solution 1 for HodgeBraessCore.surgery_inverse_psd_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:56:18.657087+00:00
-- url     : https://prove2.me/submissions/d9073078-d2c1-4767-a070-bf96f2166193

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution (a u alpha x y : Int) :
    (alpha * alpha) * (x * x) - 2 * (alpha * u) * (x * y) + (a + u * u) * (y * y) =
    (alpha * x - u * y) * (alpha * x - u * y) + a * (y * y) := by
  have h1 : (alpha * x - u * y) * (alpha * x - u * y)
      = (alpha * x) * (alpha * x) - 2 * ((alpha * x) * (u * y)) + (u * y) * (u * y) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have hc : u * y * (alpha * x) = alpha * x * (u * y) := Int.mul_comm _ _
    rw [hc]; omega
  have h2 : (alpha * x) * (alpha * x) = (alpha * alpha) * (x * x) := by
    calc alpha * x * (alpha * x)
        = alpha * (x * (alpha * x)) := by rw [Int.mul_assoc]
      _ = alpha * ((alpha * x) * x) := by rw [Int.mul_comm x (alpha * x)]
      _ = alpha * (alpha * (x * x)) := by rw [Int.mul_assoc alpha x x]
      _ = alpha * alpha * (x * x) := by rw [← Int.mul_assoc]
  have h3 : (u * y) * (u * y) = (u * u) * (y * y) := by
    calc u * y * (u * y)
        = u * (y * (u * y)) := by rw [Int.mul_assoc]
      _ = u * ((u * y) * y) := by rw [Int.mul_comm y (u * y)]
      _ = u * (u * (y * y)) := by rw [Int.mul_assoc u y y]
      _ = u * u * (y * y) := by rw [← Int.mul_assoc]
  have h4 : (alpha * x) * (u * y) = (alpha * u) * (x * y) := by
    calc alpha * x * (u * y)
        = alpha * (x * (u * y)) := by rw [Int.mul_assoc]
      _ = alpha * (u * (x * y)) := by
          rw [← Int.mul_assoc x u y, Int.mul_comm x u, Int.mul_assoc u x y]
      _ = (alpha * u) * (x * y) := by rw [← Int.mul_assoc]
  have h5 : 2 * (alpha * u) * (x * y) = 2 * ((alpha * u) * (x * y)) := Int.mul_assoc 2 _ _
  rw [h1, h2, h3, h4, h5, Int.add_mul]
  omega
