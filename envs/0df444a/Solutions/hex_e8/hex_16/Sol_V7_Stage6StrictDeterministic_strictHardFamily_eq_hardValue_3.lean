-- Prove2me | solution 3 for V7.Stage6StrictDeterministic.strictHardFamily_eq_hardValue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:47:03.067481+00:00
-- url     : https://prove2.me/submissions/6a1949a6-3293-45a0-b862-eee294723cd6

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
theorem solution (eps : ℝ) (x0 : StrictPoint) (H : ℝ)
    (x : StrictPoint) :
    strictHardFamily eps x0 H x = hardValue eps H (x 0 - x0 0) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold strictHardFamily; try unfold eps; first | rfl | ring | abel | norm_num | simp_all | grind)
