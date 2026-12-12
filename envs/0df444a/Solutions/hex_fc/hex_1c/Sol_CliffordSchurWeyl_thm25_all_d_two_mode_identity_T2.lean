-- Prove2me | solution 1 for CliffordSchurWeyl.thm25_all_d_two_mode_identity_T2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:33:41.431451+00:00
-- url     : https://prove2.me/submissions/957854a8-52a9-4f9d-8088-857cbb1977b9

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution (d : Int) :
    let m22_num := 9 * (d * d * d * d) - 64 * (d * d - 1)
    let m14_num := 9 * (d * d * d * d) - 39 * (d * d * d) - 28 * (d * d) + 192 * d - 128
    let lam_num := 9 * (d * d * d * d * d) - 31 * (d * d * d * d) - 52 * (d * d * d) + 192 * (d * d) - 128
    2 * (d - 3) * m22_num + d * m14_num = 3 * lam_num := by
  dsimp only
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
  have c1 : 2 * d * (9 * (d * d * d * d)) = 18 * (d * d * d * d * d) := by
    calc 2 * d * (9 * (d * d * d * d)) = (2 * 9) * (d * d * d * d * d) := by ac_rfl
      _ = 18 * (d * d * d * d * d) := rfl
  have c2 : d * (9 * (d * d * d * d)) = 9 * (d * d * d * d * d) := by ac_rfl
  have c3 : d * (39 * (d * d * d)) = 39 * (d * d * d * d) := by ac_rfl
  have c4 : d * (28 * (d * d)) = 28 * (d * d * d) := by ac_rfl
  have c5 : d * (192 * d) = 192 * (d * d) := by ac_rfl
  have c6 : 2 * d * (64 * (d * d)) = 128 * (d * d * d) := by
    calc 2 * d * (64 * (d * d)) = (2 * 64) * (d * d * d) := by ac_rfl
      _ = 128 * (d * d * d) := rfl
  rw [c1, c2, c3, c4, c5, c6]
  omega
