-- Prove2me | solution 2 for CanonicalStiefelLieSync.su5_center_trap_exact_quadratic_field
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:58.712003+00:00
-- url     : https://prove2.me/submissions/8a826642-41a3-4675-bbec-05c577bd82fb

import Mathlib
import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5
theorem solution :
    Z5.add (Z5.sub z5_u5 (Z5.scale 20 z5_u3)) (Z5.scale 80 z5_u) = ⟨64, 0⟩ ∧
    (1 * 1 < (5 : Int)) ∧
    (2 ^ 2 - 1 ^ 2 - 1 = (2 : Nat)) ∧
    (2 ^ 3 - 1 ^ 3 - 1 = (6 : Nat)) ∧
    (2 ^ 4 - 1 ^ 4 - 1 = (14 : Nat)) ∧
    (3 ^ 4 - 2 ^ 4 - 1 = (64 : Nat)) := by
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
