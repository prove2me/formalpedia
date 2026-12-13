-- Prove2me | solution 3 for DiamondRigidity.pillar_b_gh_counting_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:59.438574+00:00
-- url     : https://prove2.me/submissions/c222cde0-c423-4428-a745-e9075e4acf83

import Mathlib
import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset
theorem solution (n s1 s2 inter extra fsize : Nat)
    (hsum : s1 + s2 ≥ n + 2)
    (hinter_le : inter ≤ 2)
    (hinter_le_sum : inter ≤ s1 + s2)
    (hextra : (inter = 1 → extra ≥ 1) ∧ (inter = 2 → extra ≥ 2))
    (hf : fsize ≥ (s1 + s2 - inter) + extra) :
    fsize ≥ n + 2 := by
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
