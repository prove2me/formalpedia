-- Prove2me | solution 2 for Conway99Terwilliger.order3_f3_k3_orbits_allowed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:50.078726+00:00
-- url     : https://prove2.me/submissions/75394e95-20b8-4a6c-86e8-fa0e43ca1b64

import Mathlib
import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger
theorem solution :
    let valid (a : Nat) : Bool :=
      let b := 32 - a
      let c1 : Int := 3 * (4 * (b : Int) - 3 * (a : Int))
      (a ≤ 27) && (b ≤ 22) && (0 ≤ c1) && (c1 ≤ 96) && (c1.toNat / 3 ≤ 16)
    ((List.range 28).filter valid) = [16, 17, 18] := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
