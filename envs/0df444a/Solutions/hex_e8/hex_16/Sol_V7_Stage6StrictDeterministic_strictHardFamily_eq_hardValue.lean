-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.strictHardFamily_eq_hardValue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:44:03.5603+00:00
-- url     : https://prove2.me/submissions/ef0324bd-bc0b-4ffe-b851-bb9c5f24973a

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (eps : ℝ) (x0 : StrictPoint) (H : ℝ)
    (x : StrictPoint) :
    strictHardFamily eps x0 H x = hardValue eps H (x 0 - x0 0) := rfl
end V7.Stage6StrictDeterministic
