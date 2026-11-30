-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.xc_agg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:45:27.159003+00:00
-- url     : https://prove2.me/submissions/a46b1be5-5c0f-4d05-8bf3-657c6b86db05

import Mathlib
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero
import Theorems.hex_51.hex_81.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hT_xc_yc
import Theorems.hex_b7.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_int_of_unimod
import Theorems.hex_9f.hex_a2.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_mem_dual_iff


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
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} {g : Fin D.R.rS → (VS D).V}
    (hok : AggOK F0 Λ g) (hu : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ) {w : (VS D).V} (hw : w ∈ Λ) :
    xcL F0 g w ∈ Λ := by
  have h : Formalism.HermitianLatticesTheory.dual (VS D).hT Λ = Λ := hu
  rw [← h, mem_dual_iff]
  intro l hl
  rw [hT_xc_yc]
  exact int_of_unimod hu (hok l hl) hw
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
