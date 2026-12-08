-- Prove2me | solution 2 for V7.Stage6StrictDeterministic.strictHardFamily_eq_hardValue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:52:41.519865+00:00
-- url     : https://prove2.me/submissions/e065b0fa-c46e-4c22-8abf-b85506f8d888

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
theorem solution (eps : ℝ) (x0 : StrictPoint) (H : ℝ)
    (x : StrictPoint) :
    strictHardFamily eps x0 H x = hardValue eps H (x 0 - x0 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
