-- Prove2me | solution 1 for GlobalTheory.T.twistRamified_iff_scalarFormsRamified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:38:28.596024+00:00
-- url     : https://prove2.me/submissions/67400783-4e9d-4345-954b-559b678b8133

import Mathlib
import Definitions.hex_7a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistRamifiedIffScalarFormsRamified
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_45.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistRamifiedIffScalarFormsRamifiedStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_21.hex_d6.Thm_GlobalTheory_AdForm_ram_iff_scalar_ram
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.AdForm.TwRam' := by
  first | exact @GlobalTheory.AdForm.ram_iff_scalar_ram | exact GlobalTheory.AdForm.ram_iff_scalar_ram | (intros; apply GlobalTheory.AdForm.ram_iff_scalar_ram <;> assumption)
end _root_.GlobalTheory.T
