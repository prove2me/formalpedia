-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InHHClassFin.frameGram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:18.970279+00:00
-- url     : https://prove2.me/submissions/a45fa065-9f2a-4a66-aaec-01213fb053f4

import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_6f.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_HformSumRight
import Theorems.hex_b0.hex_c4.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_sig_eq
import Theorems.hex_2f.hex_94.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_det_blocks
import Theorems.hex_23.hex_95.Thm_P2M_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_J__herm_f162ae3ace7f
import Theorems.hex_45.hex_93.Thm_P2M_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_hform_J__8f64264f3f82
import Theorems.hex_98.hex_b9.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_orth_vec
import Theorems.hex_0d.hex_c0.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_vec_ne_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.UG PI.InHHClassFin
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin
variable {I : Formalism.MainNotions.S.AutInst} {S : Set (Fin I.n → I.E)}
namespace PI.UnitaryGroupMassFormula.InHHClassFin
theorem _root_.solution : FrameGram := by
  intro I S fr hS
  refine ⟨Frame.J'_herm fr, isUnit_iff_ne_zero.mpr (Frame.det_blocks fr).2, I.cm.totReal, fun ι => ?_⟩
  unfold Formalism.UG.IsDefiniteAt
  simp only [sig_eq]
  rcases hS ι with hpos | hneg
  · left
    intro x hx
    rw [Frame.hform_J']
    exact hpos _ (Frame.vec_ne_zero fr x hx) (Frame.orth_vec fr x)
  · right
    intro x hx
    rw [Frame.hform_J']
    exact hneg _ (Frame.vec_ne_zero fr x hx) (Frame.orth_vec fr x)
end PI.UnitaryGroupMassFormula.InHHClassFin
