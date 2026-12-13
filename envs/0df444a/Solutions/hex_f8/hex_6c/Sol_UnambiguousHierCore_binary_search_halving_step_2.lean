-- Prove2me | solution 2 for UnambiguousHierCore.binary_search_halving_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:06.620484+00:00
-- url     : https://prove2.me/submissions/ec05d359-0a37-4157-ab80-e93c0412b58e

import Mathlib
import Definitions.hex_4a.hex_c4.Def_UnambiguousHierCore_9YZVAR

open UnambiguousHierCore
theorem solution (k lo v : Nat)
    (hlo : lo ≤ v) (hhi : v < lo + 2 ^ (k + 1)) :
    let mid := lo + 2 ^ k
    (v < mid ∧ lo ≤ v ∧ v < lo + 2 ^ k) ∨
    (mid ≤ v ∧ mid ≤ v ∧ v < mid + 2 ^ k) := by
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
