-- Prove2me | solution 1 for ProperDelayMajorization.stability_psd_exact_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:21:13.662747+00:00
-- url     : https://prove2.me/submissions/0ff8a49e-63b1-4a20-80c6-242f519e8873

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (a c s : Int) :
    (a + c) * (a + c - 2 * s) - ((a - s) * (a - s) + (c - s) * (c - s)) =
    2 * (a * c - s * s) := by
  have h1 : (a + c) * (a + c - 2 * s) =
      a * a + 2 * (a * c) + c * c - 2 * (a * s) - 2 * (c * s) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
    have e1 : c * a = a * c := Int.mul_comm c a
    have e2 : a * (2 * s) = 2 * (a * s) := by ac_rfl
    have e3 : c * (2 * s) = 2 * (c * s) := by ac_rfl
    omega
  have h2 : (a - s) * (a - s) = a * a - 2 * (a * s) + s * s := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : s * a = a * s := Int.mul_comm s a
    omega
  have h3 : (c - s) * (c - s) = c * c - 2 * (c * s) + s * s := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : s * c = c * s := Int.mul_comm s c
    omega
  omega
