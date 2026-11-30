-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.iotaL_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:57:59.938694+00:00
-- url     : https://prove2.me/submissions/cde9e92d-eb33-498d-ab39-f3141fcc09b5

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_d6.hex_34.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_X_le_perp
import Theorems.hex_4d.hex_5f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_mem_X
import Theorems.hex_2b.hex_0c.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_iotaL_mk
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
variable {f f' : Fin D.R.rS → (VS D).V}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (hf' : IsDualF F0 f') (m : WbQ D F0) : iotaL hf' m ∈ perpS (VS D) F0.X := by
  induction m using Submodule.Quotient.induction_on with | H w => ?_
  rw [iotaL_mk]
  exact Submodule.sub_mem _ w.2 (X_le_perp F0 (xc_mem_X _))
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
