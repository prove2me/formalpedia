-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_chainStepRaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:23:57.353415+00:00
-- url     : https://prove2.me/submissions/92cb2930-4535-4b44-8612-799b28555eeb

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_3b.hex_37.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aCi
import Theorems.hex_05.hex_6b.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aCbi
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_05.hex_35.Thm_Formalism_FourierDecayAlt_P_Qx6_capelli_det_first_order_intertwines
import Theorems.hex_3e.hex_c4.Thm_P2M_Formalism_FourierDecayAlt_P_Qx6_stp_Mdim__b5feeaa85a17
import Theorems.hex_7e.hex_d8.Thm_Formalism_FourierDecayAlt_P_Qx6_capelli_first_order_expansion
import Theorems.hex_aa.hex_b6.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_rep_ev
import Theorems.hex_3d.hex_92.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_toV_rr
import Theorems.hex_97.hex_0f.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_evalPt
import Theorems.hex_39.hex_62.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_q_id
import Theorems.hex_f3.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_repT
import Theorems.hex_27.hex_22.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_repS
import Theorems.hex_18.hex_45.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_repM
import Theorems.hex_c9.hex_cf.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_repQ
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (R : Rules) (hB : BorderFull) : ChainStepRaw := by
  intro Wp Wq _ _ _ _ k r z z' π π' l D Y hz hz' hD J hJ c hc g hg hgD
  obtain ⟨hs, hl, hr, -⟩ := hJ
  have h1 := capelli_det_first_order_intertwines R hz hz' hD hs hl hr hB (uC k r l.castSucc Y)
  rw [← stp_q_id, capelli_first_order_expansion] at h1
  have h2 := stp_evalPt R.w hD.1 hs h1 hc hg hgD
  have e : uC k r l.castSucc Y - (Mdim k r l : ℂ) + 1 = uC k r l.castSucc Y - (mdim k r l.succ : ℂ) - 1 := by
    rw [stp_Mdim']
    ring
  have rP := stp_repT (E := Wq →L[ℂ] Wp) (l := l) hD.1 (uC k r l.castSucc Y)
  have rM := stp_repS (E := Wq →L[ℂ] Wp) (l := l) hD.1 (uC k r l.castSucc Y - (mdim k r l.succ : ℂ) - 1)
  have rQ := stp_repQ (E := Wq →L[ℂ] Wp) (l := l) (z := z) (z' := z') hD.1 Y
  have rI := stp_repM (E := Wq →L[ℂ] Wp) (l := l) hD.1 (sf_aCi l)
  have rJ := stp_repM (E := Wq →L[ℂ] Wp) (l := l) hD.1 (sf_aCbi l)
  have rr' := (((rP.comp ((rQ 0 0).comp rM)).add (rP.comp (rJ.comp (rQ 1 0)))).add
    (rI.comp ((rQ 0 1).comp rM))).add (rI.comp (rJ.comp (rQ 1 1)))
  have h3 := stp_rep_ev (ho1 l hD.1) rr' (sf_rr R.w l hs) hc hg hgD
  rw [stp_toV_rr R.w hD.1 hs] at h3
  simp only [← mul_assoc] at h3
  intro Φ u Pp Pm
  simp only [Pm, u, e]
  exact h2.trans h3.symm
end Formalism.FourierDecayAlt.P.Qx6
