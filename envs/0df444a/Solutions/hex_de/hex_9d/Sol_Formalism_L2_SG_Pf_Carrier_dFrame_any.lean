-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.dFrame_any
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:46:34.098249+00:00
-- url     : https://prove2.me/submissions/9337e7b9-273f-4f8b-9247-16650c717a9c

import Mathlib
import Definitions.hex_d8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJoint
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_38.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfB
import Definitions.hex_34.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPf
import Theorems.hex_75.hex_94.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_matW_liftU
import Theorems.hex_97.hex_b9.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_dframe_loc
import Theorems.hex_8d.hex_62.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_gv_pos_scale
import Theorems.hex_40.hex_cf.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_liftM_fix
import Theorems.hex_2d.hex_e1.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_liftU_mulVec
import Theorems.hex_99.hex_09.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_we
import Theorems.hex_8b.hex_7d.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_wf
import Theorems.hex_ff.hex_e5.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_wz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.PtRepPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open DFrameAtPf
variable {D : D7}
namespace Formalism.L2.SG.Pf.Carrier
theorem _root_.solution (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (s0 sc : ℝ) (hsc : sc ≠ 0)
    (i0 : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (γ : X.B.I.Ginf) (hG : ∀ v, 0 < GX X u u' s0 γ v) :
    ∃ h h', IsDFrameX X u u' sc i0 i0 γ h h' := by
  have hloc : ∀ v, ∃ h h' : Matrix (Fin D.R.k) (Fin D.R.k) ℂ,
      IsDFrame (X.B.I.ε v) (frm X u sc v) (frm X u' sc v) (uMat (γ v)) (uMat ((γ v)⁻¹)) (X.wfr u v)
        (X.wfr u' v) (i0 v) (i0 v) h h' := fun v =>
    dframe_loc (frU X u v) (frU X u' v) rfl (i0 v) (γ v) sc hsc
      (gv_pos_scale (Tw u) (Tw u') (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u)) (rv X.B.I v (X.zR u'))
        (uMat (γ v)) s0 sc hsc (hG v))
  choose H H' hH using hloc
  have hon : ∀ uu v, ∀ i j, hJ (X.B.I.ε v) (X.wfr uu v i) (X.wfr uu v j) = if i = j then 1 else 0 :=
    fun uu v => X.wfr_on uu v
  have hmem : ∀ uu (U : ∀ v, Matrix (Fin D.R.k) (Fin D.R.k) ℂ) (hU : ∀ v, U v ∈ Matrix.unitaryGroup _ ℂ),
      (fun v => liftU (X.wfr uu v) (hon uu v) (U v) (hU v) : X.B.I.Ginf) ∈ HsetU X uu := by
    intro uu U hU v x hx
    show uMat (liftU (X.wfr uu v) (hon uu v) (U v) (hU v)) *ᵥ rv X.B.I v x = rv X.B.I v x
    rw [liftU_mulVec]
    refine liftM_fix _ _ fun i => ?_
    rcases hx with (⟨a, rfl⟩ | ⟨a, rfl⟩) | hx
    · exact (frU X uu v).we i a
    · exact (frU X uu v).wf i a
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact (frU X uu v).wz i
  have hmat : ∀ uu (U : ∀ v, Matrix (Fin D.R.k) (Fin D.R.k) ℂ) (hU : ∀ v, U v ∈ Matrix.unitaryGroup _ ℂ) v,
      Formalism.L2.SG.HidaSetting.matW X.B.I (X.wfr uu v) v (fun v => liftU (X.wfr uu v) (hon uu v) (U v) (hU v)) = U v :=
    fun uu U hU v => matW_liftU (X.wfr uu v) (hon uu v) (U v) (hU v)
  refine ⟨fun v => liftU (X.wfr u v) (hon u v) (H v) (hH v).1,
    fun v => liftU (X.wfr u' v) (hon u' v) (H' v) (hH v).2.1,
    hmem u H (fun v => (hH v).1), hmem u' H' (fun v => (hH v).2.1), fun v => ?_⟩
  rw [hmat u H (fun v => (hH v).1) v, hmat u' H' (fun v => (hH v).2.1) v]
  exact hH v
end Formalism.L2.SG.Pf.Carrier
