-- Prove2me | solution 1 for GlobalTheory.TypeAsm.GLinkPf.mem_gam_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:14:55.55615+00:00
-- url     : https://prove2.me/submissions/e921c41d-11eb-4d22-9289-e451e880c23b

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Definitions.hex_1e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProof
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_7c.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibRat
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_ca.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointsBaseLatticeStabilizerFixedFrameUnipote
import Theorems.hex_1c.hex_49.Thm_GlobalTheory_TypeAsm_GLinkPf_inN_of_nlam
import Theorems.hex_3d.hex_94.Thm_GlobalTheory_TypeAsm_GLinkPf_smul_top
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
import Theorems.hex_07.hex_47.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_clear
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_0c.hex_c5.Thm_Formalism_L2_SG_TermDef_one_mem_NLam
import Theorems.hex_41.hex_66.Thm_Formalism_MainNotions_BridgeLemma_LocGen_inv
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_45.hex_b8.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_mul
import Theorems.hex_95.hex_e6.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_mul
import Theorems.hex_d9.hex_46.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_one
import Theorems.hex_d8.hex_29.Thm_Formalism_MainNotions_KappaEndpoints_NgmInt_mul
import Theorems.hex_46.hex_75.Thm_Formalism_MainNotions_KappaEndpoints_NgmLP_mul
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_KappaEndpoints_NgmLow_mul
import Theorems.hex_2a.hex_72.Thm_Formalism_MainNotions_KappaEndpoints_NgmUP_mul__2a7299
import Theorems.hex_a3.hex_fd.Thm_Formalism_MainNotions_KappaEndpoints_NgmUp_mul
import Theorems.hex_62.hex_08.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_one
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_88.hex_0f.Thm_Formalism_MainNotions_S_Lem_Cnt_one_mem_NLam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_87.hex_21.Thm_GlobalTheory_LoopC_FrEqv_mul_mem_NLam
import Theorems.hex_69.hex_d2.Thm_GlobalTheory_LoopC_FrEqv_one_mem_NLam
import Theorems.hex_36.hex_1a.Thm_GlobalTheory_LoopC_FrEqv_symm_mem_NLam
import Theorems.hex_9b.hex_1b.Thm_GlobalTheory_TypeAsm_FibProof_gmap_eq_smul
import Theorems.hex_79.hex_56.Thm_GlobalTheory_TypeAsm_FibProof_nlam_of_inN
import Theorems.hex_d4.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_mul_46e16208f155
import Theorems.hex_7e.hex_08.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_one_6713af968f81
import Theorems.hex_d1.hex_f2.Thm_P2M_Formalism_MainNotions_S_Lem_Comparison__one_mem_NLam_2aa879443ad4
import Theorems.hex_52.hex_6d.Thm_PI_GGConvScalarW_IsUTm_mul
import Theorems.hex_49.hex_36.Thm_PI_TCS_UT_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.GLinkPf
variable {D : D7} {X : HidaSetting D}
namespace GlobalTheory.TypeAsm.GLinkPf
theorem _root_.solution (u : D.what₂.Word) (N : GlobalTheory.DegCnt.NF (HV D) D.R.rS) (hF : N.F = F0 X u)
    (hF' : N.F' = F0 X u) (n : (VS D).V ≃ₗ[D.host.E] (VS D).V) :
    n ∈ N.Gam (VS D).L0 ↔ n ∈ NLam (VS D).L0 (lf D (X.Fu u)) := by
  unfold GlobalTheory.DegCnt.NF.Gam GlobalTheory.DegCnt.NF.R
  rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨hR, hst⟩
    have hT : n ∈ NLam ⊤ (lf D (X.Fu u)) := by
      clear hst
      induction hR using Subgroup.closure_induction with
      | mem s hs =>
        have h1 := hs.1
        rw [hF] at h1
        exact GlobalTheory.TypeAsm.FibProof.nlam_of_inN (lf D (X.Fu u)).fl (tu_ne D u) h1 (smul_top s)
      | one => exact GlobalTheory.LoopC.FrEqv.one_mem_NLam
      | mul x y _ _ hx hy => exact GlobalTheory.LoopC.FrEqv.mul_mem_NLam hy hx
      | inv x _ hx => exact GlobalTheory.LoopC.FrEqv.symm_mem_NLam hx
    exact ⟨⟨hT.1.1, by rw [GlobalTheory.TypeAsm.FibProof.gmap_eq_smul]; exact hst⟩, hT.2.1, hT.2.2⟩
  · intro h
    refine ⟨Subgroup.subset_closure ?_, ?_⟩
    · have h1 : (F0 X u).InN (n : (VS D).V →ₗ[D.host.E] (VS D).V) := inN_of_nlam (lf D (X.Fu u)).fl (tu_ne D u) h
      rw [hF, hF']
      exact ⟨h1, h1⟩
    · rw [← GlobalTheory.TypeAsm.FibProof.gmap_eq_smul]; exact h.1.2
end GlobalTheory.TypeAsm.GLinkPf
