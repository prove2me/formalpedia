-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.iotaL_hT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:26:24.145433+00:00
-- url     : https://prove2.me/submissions/6770184d-007d-4178-9e3d-86be8d29d919

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_a7.hex_c7.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hX_X
import Theorems.hex_9c.hex_f3.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hX_perp
import Theorems.hex_b5.hex_05.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hperp_X
import Theorems.hex_4d.hex_5f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_mem_X
import Theorems.hex_2b.hex_0c.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_iotaL_mk
import Theorems.hex_0f.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hWb_mk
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
theorem _root_.solution (hf' : IsDualF F0 f') (m m' : WbQ D F0) :
    (VS D).hT (iotaL hf' m) (iotaL hf' m') = hWb D F0 m m' := by
  induction m using Submodule.Quotient.induction_on with | H w => ?_
  induction m' using Submodule.Quotient.induction_on with | H w' => ?_
  rw [iotaL_mk, iotaL_mk, hWb_mk]
  have h1 : (VS D).hT (xcL F0 f' w.1) w'.1 = 0 := hX_perp F0 (xc_mem_X _) w'.2
  have h2 : (VS D).hT w.1 (xcL F0 f' w'.1) = 0 := hperp_X F0 w.2 (xc_mem_X _)
  have h3 : (VS D).hT (xcL F0 f' w.1) (xcL F0 f' w'.1) = 0 := hX_X F0 (xc_mem_X _) (xc_mem_X _)
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, h1, h2, h3]
  ring
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
