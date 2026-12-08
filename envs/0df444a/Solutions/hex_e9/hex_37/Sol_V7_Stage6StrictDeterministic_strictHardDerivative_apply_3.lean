-- Prove2me | solution 3 for V7.Stage6StrictDeterministic.strictHardDerivative_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:24.022506+00:00
-- url     : https://prove2.me/submissions/cee62f9d-de5e-417d-bdeb-63f118890372

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
theorem solution (eps : ℝ) (x0 : StrictPoint) (H : ℝ)
    (x : StrictPoint) (i : Fin 1) :
    strictHardDerivative eps x0 H x i = hardSlope eps H (x 0 - x0 0) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold strictHardDerivative; try unfold eps; first | rfl | simp_all | ring | omega | grind | aesop)
