-- Prove2me | solution 2 for V7.Stage6StrictDeterministic.strictHardDerivative_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:41:48.004953+00:00
-- url     : https://prove2.me/submissions/8a2d1b75-3c4a-4a38-93b3-a5adaa7927b9

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
theorem solution (eps : ℝ) (x0 : StrictPoint) (H : ℝ)
    (x : StrictPoint) (i : Fin 1) :
    strictHardDerivative eps x0 H x i = hardSlope eps H (x 0 - x0 0) := by 
  rfl
