-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.strictHardDerivative_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:32:27.288359+00:00
-- url     : https://prove2.me/submissions/0ad253d8-d0de-40ed-8704-d485465e57bd

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (eps : ℝ) (x0 : StrictPoint) (H : ℝ)
    (x : StrictPoint) (i : Fin 1) :
    strictHardDerivative eps x0 H x i = hardSlope eps H (x 0 - x0 0) := rfl
end V7.Stage6StrictDeterministic
