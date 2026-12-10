-- Prove2me | solution 1 for GlobalTheory.LamQBCong.entry_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T15:18:34.735286+00:00
-- url     : https://prove2.me/submissions/1e50dd5e-0316-474e-90e5-211cd8cd8080

import Mathlib
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedK1BlockDecomposition
import Definitions.hex_31.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockDetResidueCharEqOneOfCongModQ
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_e6.hex_0c.Thm_Formalism_L2_Col_ChainCounts_intAt_neg
import Theorems.hex_96.hex_49.Thm_Formalism_L2_Col_ChainCounts_intAt_sub
import Theorems.hex_f6.hex_21.Thm_Formalism_L2_Col_ChainCounts_qOf_ne_zero
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_29.hex_1d.Thm_Formalism_L2_Ker_LLz_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_f5.hex_30.Thm_Formalism_L2_Ker_single_mem_stdAt
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_e6.hex_02.Thm_GlobalTheory_CharValCompare_single_mem_stdAt
import Theorems.hex_0a.hex_26.Thm_GlobalTheory_CharVal_MaxV_mul
import Theorems.hex_d7.hex_79.Thm_GlobalTheory_CongLevel_intAt_nat
import Theorems.hex_30.hex_a3.Thm_GlobalTheory_DatumLaw_SuppQ_mul
import Theorems.hex_05.hex_50.Thm_GlobalTheory_LastSteps_Good_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_16.hex_42.Thm_GlobalTheory_Mem_Col2_Reads_mul
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_Proof_NormalFormAtPrime_qOf_ne_zero
import Theorems.hex_8d.hex_0f.Thm_GlobalTheory_TopInv_intAt_nat
import Theorems.hex_16.hex_70.Thm_GlobalTheory_TopStep_intAt_nat
import Theorems.hex_63.hex_90.Thm_GlobalTheory_TopStep_intAt_neg
import Theorems.hex_51.hex_43.Thm_GlobalTheory_TopStep_intAt_sub
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
import Theorems.hex_39.hex_6b.Thm_GlobalTheory_TopStep_redP_eq_zero_of_div
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_TopStep_reduction_sub
import Theorems.hex_76.hex_28.Thm_P2M_PI_TwChrOne_Pf_reduction_one__0dd7341336c8
import Theorems.hex_32.hex_c9.Thm_PI_TwChrOne_Pf_reduction_zero
import Theorems.hex_0b.hex_de.Thm_PI_TwNormLat_W_intAt_neg
import Theorems.hex_9b.hex_2e.Thm_PI_TwNormLat_W_intAt_sub
import Theorems.hex_43.hex_dd.Thm_PI_TwNormLat_W_mem_stdAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.LamQBCong
open GlobalTheory.TopStep
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K]
namespace GlobalTheory.LamQBCong
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {N : ℕ} (g : HomE E N N)
    (hg : ∀ x ∈ stdAt E N P, (qOf P : E)⁻¹ • (g x - x) ∈ stdAt E N P) (s t : Fin N) :
    IntAt P (g (Pi.single t 1) s) ∧ redP P (g (Pi.single t 1) s) = if s = t then 1 else 0 := by
  classical
  have hq0 : ((qOf P : ℕ) : E) ≠ 0 := qOf_ne_zero
  have hx := mem_stdAt.1 (hg _ (single_mem_stdAt (P := P) t)) s
  set δ : E := (Pi.single t (1 : E) : Sp E N) s with hδ
  have hδI : IntAt P δ := mem_stdAt.1 (single_mem_stdAt (P := P) t) s
  have hdiv : IntAt P ((g (Pi.single t 1) s - δ) / (qOf P : E)) := by
    have e : (((qOf P : E)⁻¹ • (g (Pi.single t 1) - Pi.single t 1) : Sp E N)) s = (g (Pi.single t 1) s - δ) / (qOf P : E) := by
      rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [← e]
    exact hx
  have hI : IntAt P (g (Pi.single t 1) s - δ) := by
    have e : g (Pi.single t 1) s - δ = (qOf P : E) * ((g (Pi.single t 1) s - δ) / (qOf P : E)) := by
      field_simp
    rw [e]
    exact (intAt_nat _).mul hdiv
  have hI' : IntAt P (g (Pi.single t 1) s) := by
    have := intAt_sub hI (intAt_neg hδI)
    rwa [sub_neg_eq_add, sub_add_cancel] at this
  refine ⟨hI', ?_⟩
  have h0 := redP_eq_zero_of_div hdiv
  rw [reduction_sub hI' hδI, sub_eq_zero] at h0
  rw [h0, hδ, Pi.single_apply]
  split_ifs
  · exact reduction_one₂
  · exact reduction_zero
end GlobalTheory.LamQBCong
