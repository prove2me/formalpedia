-- Prove2me | solution 1 for CliffordSchurWeyl.thm36_clifford_haar_ratio_peak_d8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:36:24.089158+00:00
-- url     : https://prove2.me/submissions/e04098ed-f818-4794-8c25-db3776e4ca46

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq

open CliffordSchurWeyl

theorem solution (d : Int) (hd : 8 ≤ d) :
    2 * ((d - 2) * (d - 2)) < 2 * d * (d - 3) ∧
    9 * (2 * d * (d - 3)) ≤ 20 * ((d - 2) * (d - 2)) := by
  rw [mul_sub_sq d 2]
  refine ⟨?_, ?_⟩
  · simp only [Int.mul_sub]
    have c1 : 2 * d * d = 2 * (d * d) := by ac_rfl
    have c2 : 2 * d * 3 = 6 * d := by ac_rfl
    rw [c1, c2]; omega
  · have hdiff :
        20 * (d * d - 2 * (d * 2) + 2 * 2) - 9 * (2 * d * (d - 3)) =
        2 * (d - 8) * (d - 5) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
      have c1 : 2 * d * d = 2 * (d * d) := by ac_rfl
      have c2 : 9 * (2 * (d * d)) = 18 * (d * d) := by
        calc 9 * (2 * (d * d)) = (9 * 2) * (d * d) := by ac_rfl
          _ = 18 * (d * d) := rfl
      rw [c1, c2]; omega
    have hpos : 0 ≤ 2 * (d - 8) * (d - 5) := Int.mul_nonneg (by omega) (by omega)
    omega
