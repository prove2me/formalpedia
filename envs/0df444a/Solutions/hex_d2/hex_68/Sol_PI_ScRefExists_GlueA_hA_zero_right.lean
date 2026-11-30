-- Prove2me | solution 1 for PI.ScRefExists.GlueA.hA_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T10:20:10.991221+00:00
-- url     : https://prove2.me/submissions/361247ab-86db-41d7-9cf6-8f9f1f4c662d

import Mathlib
import Definitions.hex_08.hex_b7.Def_Formalism_PeriodIntegrals_ScRefExists
import Definitions.hex_cb.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_HANegRight
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S
open scoped TensorProduct
open PI PI.ScRefExists PI.ScRefExists.GlueA
variable (I : Formalism.MainNotions.S.AutInst)
namespace PI.ScRefExists.GlueA
theorem _root_.solution (x : VA I) : hA I x 0 = 0 := by
  simp [hA, Formalism.UG.hform]
end PI.ScRefExists.GlueA
