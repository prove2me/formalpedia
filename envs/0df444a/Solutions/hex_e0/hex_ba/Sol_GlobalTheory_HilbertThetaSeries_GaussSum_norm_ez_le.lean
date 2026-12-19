-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.GaussSum.norm_ez_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T17:32:29.631513+00:00
-- url     : https://prove2.me/submissions/eb940e3a-ab3f-4d22-a9ff-5303eedd3292

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_d7.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramQuadFormTotallyPositiveProperness
import Definitions.hex_a7.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_GaussSumBound
import Theorems.hex_de.hex_e6.Thm_GlobalTheory_HilbertThetaSeries_GaussSum_norm_ez
import Theorems.hex_ea.hex_e8.Thm_GlobalTheory_HilbertThetaSeries_GaussSum_inv_le_fac
import Theorems.hex_86.hex_03.Thm_GlobalTheory_HilbertThetaSeries_GaussSum_fac_le_prod
import Theorems.hex_cf.hex_a7.Thm_GlobalTheory_HilbertThetaSeries_GaussSum_one_le_size
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_89.hex_fe.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_im_pos
import Theorems.hex_88.hex_c7.Thm_Formalism_MainNotions_WeightFamilies_Wt_one_le_size
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.GaussSum
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] [DecidableEq κ]
variable [IsTotallyReal F]
namespace GlobalTheory.HilbertThetaSeries.GaussSum
theorem _root_.solution (ξ : F) (hξ : ∀ v, 0 ≤ reAt v ξ) (z : Hn F) (B : ℝ) (hB : B ≤ ∑ v, reAt v ξ) :
    ‖ez ξ z‖ ≤ Real.exp (-(2 * Real.pi / ∏ w, (1 + ‖(z w : ℂ)‖ ^ 2) / (z w).im) * B) := by
  rw [norm_ez]
  apply Real.exp_le_exp.mpr
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ w, (1 + ‖(z w : ℂ)‖ ^ 2) / (z w).im := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ one_le_size z
  have hP0 : 0 < P := by linarith
  have hy : ∀ v, 1 / P ≤ (z v).im := fun v => by
    have h1 : 1 / (z v).im ≤ P := hP ▸ (inv_le_fac (z v)).trans (fac_le_prod z v)
    exact (one_div_le hP0 (z v).im_pos).mpr h1
  rw [← hP]
  have h2 : (∑ v, reAt v ξ) * (1 / P) ≤ ∑ v, reAt v ξ * (z v).im := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hy v) (hξ v)
  have h3 : B * (1 / P) ≤ (∑ v, reAt v ξ) * (1 / P) := mul_le_mul_of_nonneg_right hB (by positivity)
  have h4 : -(2 * Real.pi / P) * B = -(2 * Real.pi) * (B * (1 / P)) := by ring
  rw [h4]
  have := Real.pi_pos
  nlinarith
end GlobalTheory.HilbertThetaSeries.GaussSum
