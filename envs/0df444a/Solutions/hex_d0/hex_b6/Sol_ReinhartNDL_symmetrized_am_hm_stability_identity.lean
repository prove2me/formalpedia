-- Prove2me | solution 1 for ReinhartNDL.symmetrized_am_hm_stability_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:40:09.080519+00:00
-- url     : https://prove2.me/submissions/19359517-b4c0-439d-8b50-065e09e0f3aa

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK
import Theorems.hex_37.hex_e1.Thm_ReinhartNDL_mul_sq
import Theorems.hex_13.hex_e6.Thm_ReinhartNDL_sq_sub

open ReinhartNDL

theorem solution (M X : Int) :
    M * M * (M - X) + M * M * X - 4 * M * (X * (M - X))
      = M * ((2 * X - M) * (2 * X - M)) := by
  have hL : M * M * (M - X) + M * M * X - 4 * M * (X * (M - X))
      = M * (M * (M - X) + M * X - 4 * (X * (M - X))) := by
    rw [Int.mul_sub M, Int.mul_add M, Int.mul_assoc M M (M - X), Int.mul_assoc M M X,
        Int.mul_assoc 4 M (X * (M - X)), ← Int.mul_assoc M 4 (X * (M - X)),
        Int.mul_comm M 4, Int.mul_assoc 4 M (X * (M - X))]
  rw [hL]
  apply congrArg (M * ·)
  rw [sq_sub (2 * X) M, Int.mul_sub M M X, Int.mul_sub X M X, Int.mul_sub 4]
  have h3 : (2 * X) * (2 * X) = 4 * (X * X) := by
    rw [mul_sq 2 X]
    have : (2 : Int) * 2 = 4 := rfl
    rw [this]
  have h2 : 2 * (2 * X * M) = 4 * (X * M) := by
    rw [Int.mul_assoc 2 X M, ← Int.mul_assoc 2 2 (X * M)]
    have : (2 : Int) * 2 = 4 := rfl
    rw [this]
  rw [h3, h2]
  have hMX : M * X = X * M := Int.mul_comm M X
  omega
