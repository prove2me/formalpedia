-- Prove2me | solution 1 for V7.Stage8Main.aboveConstant_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:22:56.980142+00:00
-- url     : https://prove2.me/submissions/e0aa9c45-be50-4f8e-9518-2aceb867860c

import Definitions.hex_43.hex_d5.Def_V7_Proofs_Stage1E03_Proof
import Definitions.hex_b8.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Proof
import Definitions.hex_ac.hex_c5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Proof
import Definitions.hex_ab.hex_5b.Def_V7_Proofs_Stage2Resume_Closure
import Definitions.hex_78.hex_36.Def_V7_Proofs_Stage8Main_LocalDispatch
import Theorems.hex_93.hex_6f.Thm_V7_aboveTrial


set_option autoImplicit true
open V7 V7.Stage8Main
namespace V7.Stage8Main
theorem _root_.solution (p : ℝ) (hp : 2 < p) :
    0 < aboveConstant p hp :=
  (Classical.choose_spec (V7.aboveTrial p hp)).1
end V7.Stage8Main
