-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.thtA_eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:18:51.585469+00:00
-- url     : https://prove2.me/submissions/25889a40-d6fc-4f2a-8776-062dce6056fb

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_25.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_prWv_inW
import Theorems.hex_4b.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_frame_inW
import Theorems.hex_7d.hex_b9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_frame_uw
import Theorems.hex_f9.hex_10.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_prWv_uw
import Theorems.hex_45.hex_13.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_ebM_conj
import Theorems.hex_a2.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_GW_ebM
import Theorems.hex_66.hex_53.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_ecOp_conj
import Theorems.hex_f3.hex_09.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_sandw_apply
import Theorems.hex_03.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_thtA_indep
import Theorems.hex_a9.hex_41.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_mulVec_conj_cancel
import Theorems.hex_01.hex_be.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_sandw_conj
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_93.hex_5b.Thm_Formalism_FourierDecayAlt_P_Qx2_herm_uh
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_8b.hex_2a.Thm_Formalism_FourierDecayAlt_P_SandwichRhoAction_sandw_apply
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
import Theorems.hex_8f.hex_77.Thm_Formalism_FourierDecayAlt_Q_TInvW_herm_uh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {z z' : Fin (2 * r + k + 1) → ℂ}
  {π : B.Mat k r → (Wp →L[ℂ] Wp)} {π' : B.Mat k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) (hR : Qr.IsRepW k r z π)
    (hz' : inWb k r z') (hT' : 0 < Tz k r z') (hR' : Qr.IsRepW k r z' π')
    {F F' : Fin k → Fin (2 * r + k + 1) → ℂ} (hF : Q.IsFrameOf k r [z] F) (hF' : Q.IsFrameOf k r [z'] F')
    {h h' : B.Mat k r} (hh : h ∈ UWset k r z) (hh' : h' ∈ UWset k r z') (a a' : Fin (2 * r + k + 1) → ℂ)
    (ι : B.Mat k r) (X : Wq →L[ℂ] Wp) :
    thtA k r z z' π π' F F' (h *ᵥ a) (h' *ᵥ a') (h * ι * h'⁻¹) ((π h).comp (X.comp (π' h'⁻¹))) =
      (π h).comp ((thtA k r z z' π π' F F' a a' ι X).comp (π' h'⁻¹)) := by
  rw [thtA_indep hz hT hR hz' hT' hR' hF (frame_uw hh hF) hF' (frame_uw hh' hF')]
  conv_rhs => rw [← sandw_apply (π h) (π' h'⁻¹)]
  unfold thtA
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul]
  congr 1
  · rw [mulVec_conj_cancel hh'.1, P.Qx2.herm_uh hh.1]
  rw [prWv_uw hz hT hh, prWv_uw hz' hT' hh', ← ebM_conj hh.1,
    ← ebM_conj hh'.1, ecOp_conj hR hh (GW_ebM (prWv_inW hz hT a) (frame_inW hF p)),
    ecOp_conj hR' hh' (GW_ebM (frame_inW hF' q) (prWv_inW hz' hT' a')), sandw_conj hR hR' hh hh', sandw_apply]
  exact rfl
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
