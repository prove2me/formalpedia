-- Prove2me | solution 2 for WindmillFriendsSNFCore.t05_q_subtop_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:17.121548+00:00
-- url     : https://prove2.me/submissions/c94fa181-7280-4a34-a338-58b62df80f62

import Mathlib
import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore
theorem solution :
    (2 - 1) * (2 * 2 - 1) = 3 ∧
    (3 - 1) * (2 * 3 - 1) = 10 ∧
    (4 - 1) * (2 * 4 - 1) = 21 ∧
    (5 - 1) * (2 * 5 - 1) = 36 := by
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
