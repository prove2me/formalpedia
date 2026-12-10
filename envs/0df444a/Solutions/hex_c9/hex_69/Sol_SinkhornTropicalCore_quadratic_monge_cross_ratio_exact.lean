-- Prove2me | solution 1 for SinkhornTropicalCore.quadratic_monge_cross_ratio_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:10:54.965447+00:00
-- url     : https://prove2.me/submissions/25bd1d35-e6bd-4ad9-b176-de2f5e4b3095

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (i i' j j' : Int) :
    quadCost i j' + quadCost i' j - quadCost i j - quadCost i' j' =
    2 * (i' - i) * (j' - j) := by
  simp only [quadCost]
  have h1 : (i - j') * (i - j') = i * i - 2 * (i * j') + j' * j' := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm j' i]; omega
  have h2 : (i' - j) * (i' - j) = i' * i' - 2 * (i' * j) + j * j := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm j i']; omega
  have h3 : (i - j) * (i - j) = i * i - 2 * (i * j) + j * j := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm j i]; omega
  have h4 : (i' - j') * (i' - j') = i' * i' - 2 * (i' * j') + j' * j' := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm j' i']; omega
  have h5 : 2 * (i' - i) * (j' - j) =
            2 * (i' * j') - 2 * (i' * j) - 2 * (i * j') + 2 * (i * j) := by
    rw [Int.mul_assoc 2 (i' - i) (j' - j), Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_sub, Int.mul_sub, Int.mul_sub]
    omega
  rw [h1, h2, h3, h4, h5]; omega
