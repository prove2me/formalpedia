-- Prove2me | solution 2 for GlobalTheory.LogResBound.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:28:58.878713+00:00
-- url     : https://prove2.me/submissions/b715b3c8-ef8f-464b-bafa-49baf8a8742a

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_84.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphicStatement
import Definitions.hex_09.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBoundStatement
import Definitions.hex_c8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBoundStatement
import Definitions.hex_f4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBoundTwoStatement
import Definitions.hex_c7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogResidueChernBoundProjective
import Theorems.hex_b5.hex_2e.Thm_GlobalTheory_LogResBound_log_residue_first_chern_bound
import Theorems.hex_d3.hex_34.Thm_GlobalTheory_LogResBound_divBound
import Theorems.hex_5d.hex_70.Thm_GlobalTheory_LogResBound_secPull
import Theorems.hex_8c.hex_fd.Thm_P2M_GlobalTheory_LogResBound_mInt_congr___1e2cd1cc00f3
import Theorems.hex_53.hex_55.Thm_GlobalTheory_LogResBound_mInt_zero
import Theorems.hex_b0.hex_18.Thm_P2M_GlobalTheory_LogResBound_MIntegrable_neg__130cc2bd890b
import Theorems.hex_e8.hex_73.Thm_GlobalTheory_LogResBound_smooth_comp_holo
import Theorems.hex_b6.hex_0f.Thm_GlobalTheory_LogResBound_jointSNC_zero
import Theorems.hex_70.hex_45.Thm_GlobalTheory_LogResBound_mix_swap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_71.hex_55.Thm_GlobalTheory_ChernLevineNirenberg_mInt_zero
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_cb.hex_e8.Thm_GlobalTheory_LogResCurv_smooth_comp_holo
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_f6.hex_3f.Thm_ReciprocityTheory_AnForm_M_PLC_mInt_zero
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_c4.hex_9e.Thm_ReciprocityTheory_AnForm_M_logNormIntegrable
import Theorems.hex_6d.hex_59.Thm_ReciprocityTheory_AnForm_M_mIntAdd
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_45.hex_f3.Thm_ReciprocityTheory_AnForm_M_poincareLelong
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_1d.hex_94.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_mInt_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.LogResBound
noncomputable section
namespace GlobalTheory.LogResBound
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s → (∀ y, normSec L s y ≤ 1) →
    ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas n Y),
    IsProjective B → ∀ (μ : Y → X) (hμ : HoloMap B A μ) (r : ℕ) (W : Fin r → Set Y)
    (e : Fin (m + 1) → Fin r → ℕ),
    IsJointSNC B μ (Fin.cons L Λ) (Fin.cons s σ) W e →
    (∀ k, 1 ≤ e 0 k → (∃ i : Fin m, 1 ≤ e i.succ k) → RankDropAlong A μ B (W k)) →
    ∀ (w : ℕ → X → ℝ) (K : ℝ), (∀ R, A.Smooth (w R)) → (∀ R, IsPsh A (α + LocPot.ofFun (w R))) →
    (∀ R x, x ∉ boundary σ →
        -(K * (1 + ∑ i, Real.log (rFun (Λ i) (σ i) x))) ≤ w R x ∧ w R x ≤ 0) →
    ∃ C : ℝ, ∀ (R i : ℕ), i < n →
      mInt B (fun k : Fin n => if (k : ℕ) < i + 1 then (α + LocPot.ofFun (w R)).pullback μ hμ.1 else α.pullback μ hμ.1) (fun y => -logNormSec L s (μ y)) ≤
        mInt B (fun k : Fin n => if (k : ℕ) < i then (α + LocPot.ofFun (w R)).pullback μ hμ.1 else α.pullback μ hμ.1) (fun y => -logNormSec L s (μ y)) + C := by
  intro d X _ _ _ A m α Λ σ c hBS L s hL hs hs1 n Y _ _ _ B hproj μ hμ r W e hJ hRD w K hw hpsh hbd
  cases n with
  | zero => exact ⟨0, fun R i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n =>
  obtain ⟨C1, hC1⟩ := log_residue_first_chern_bound d X A m α Λ σ c hBS L s hL hs hs1 n Y B hproj μ hμ r W e hJ w K hw hpsh hbd
  obtain ⟨Bk, hBk, C2, hC2⟩ :=
    divBound d X A m α Λ σ c hBS L s hL hs hs1 n Y B hproj μ hμ r W e hJ hRD w K hw hpsh hbd
  refine ⟨C1 + ∑ k, (e 0 k : ℝ) * C2, fun R i hi => ?_⟩
  have hα : IsPotential A α := hBS.1
  have hL' : IsPotential B (L.pullback μ hμ.1) := isPotentialPullback A B μ hμ L hL
  have hs' := secPull d (n + 1) X Y A B μ hμ L s hs
  have hsnc := jointSNC_zero hμ L Λ s σ W e hJ
  have hΦpot : IsPotential B ((α + LocPot.ofFun (w R)).pullback μ hμ.1) :=
    isPotentialPullback A B μ hμ _ (isPotentialAdd A α _ hα (isPotential_ofFun A _ (hw R)))
  have hapot : IsPotential B (α.pullback μ hμ.1) := isPotentialPullback A B μ hμ α hα
  have hv : B.Smooth (fun y => w R (μ y)) := smooth_comp_holo A B μ hμ (w R) (hw R)
  have hsw := mix_swap ((α + LocPot.ofFun (w R)).pullback μ hμ.1) (α.pullback μ hμ.1) n i hi
  obtain ⟨T, hT⟩ : ∃ T : Fin n → LocPot Y,
      T = fun k : Fin n => if (k : ℕ) + 1 ≤ i then (α + LocPot.ofFun (w R)).pullback μ hμ.1 else α.pullback μ hμ.1 := ⟨_, rfl⟩
  rw [← hT] at hsw
  have hTmix : ∀ k, T k = (α + LocPot.ofFun (w R)).pullback μ hμ.1 ∨ T k = α.pullback μ hμ.1 := by
    intro k; rw [hT]; dsimp only; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hTpot : ∀ k, IsPotential B (T k) := fun k => by
    rcases hTmix k with h | h <;> rw [h] <;> assumption
  have hcons : ∀ P : LocPot Y, IsPotential B P → ∀ k, IsPotential B ((Fin.cons P T : Fin (n + 1) → LocPot Y) k) :=
    fun P hP k => by
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hP
      · simpa using hTpot k
  have hint : ∀ Φ : Fin (n + 1) → LocPot Y, (∀ k, IsPotential B (Φ k)) →
      MIntegrable B Φ (fun y => -logNormSec L s (μ y)) :=
    fun Φ hΦ => MIntegrable.neg' (logNormIntegrable B _ _ (e 0) W hL' hs' hsnc Φ hΦ)
  have e1 : mInt B (fun k : Fin (n + 1) => if (k : ℕ) < i + 1 then (α + LocPot.ofFun (w R)).pullback μ hμ.1 else α.pullback μ hμ.1) (fun y => -logNormSec L s (μ y)) =
      mInt B (Fin.cons ((α + LocPot.ofFun (w R)).pullback μ hμ.1) T) (fun y => -logNormSec L s (μ y)) := by
    rw [← mIntSymm B _ (Equiv.swap (0 : Fin (n + 1)) ⟨i, hi⟩), hsw.1]
  have e2 : mInt B (fun k : Fin (n + 1) => if (k : ℕ) < i then (α + LocPot.ofFun (w R)).pullback μ hμ.1 else α.pullback μ hμ.1) (fun y => -logNormSec L s (μ y)) =
      mInt B (Fin.cons (α.pullback μ hμ.1) T) (fun y => -logNormSec L s (μ y)) := by
    rw [← mIntSymm B _ (Equiv.swap (0 : Fin (n + 1)) ⟨i, hi⟩), hsw.2]
  have e3 : mInt B (Fin.cons ((α + LocPot.ofFun (w R)).pullback μ hμ.1) T) (fun y => -logNormSec L s (μ y)) =
      mInt B (Fin.cons (α.pullback μ hμ.1 + LocPot.ofFun (fun y => w R (μ y))) T) (fun y => -logNormSec L s (μ y)) :=
    mInt_congr_φ B _ _ (fun k => by refine Fin.cases ?_ (fun k => ?_) k <;> rfl) _
  have e4 := mIntAdd B (α.pullback μ hμ.1) (LocPot.ofFun (fun y => w R (μ y))) T hapot (isPotential_ofFun B _ hv) hTpot
    (fun y => -logNormSec L s (μ y)) (hint _ (hcons _ hapot)) (hint _ (hcons _ (isPotential_ofFun B _ hv)))
  have e5 : mInt B (Fin.cons (LocPot.ofFun (fun y => w R (μ y))) T) (fun y => -logNormSec L s (μ y)) =
      -mInt B (Fin.cons (LocPot.ofFun (fun y => w R (μ y))) T) (logNormSec (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z))) := by
    have hc := hcons _ (isPotential_ofFun B _ hv)
    have := mIntLinear B _ hc (-1) (logNormSec (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z))) (fun _ => 0)
      (logNormIntegrable B _ _ (e 0) W hL' hs' hsnc _ hc) (mIntegrableCont B _ hc _ continuous_const)
    rw [mInt_zero] at this
    have hfun : (fun y => -logNormSec L s (μ y)) = (fun x => -1 * logNormSec (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z)) x + 0) := by
      funext y; simp [logNormSec, LocPot.pullback]
    rw [hfun, this]; ring
  have e6 := poincareLelong B (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z)) (e 0) W Bk hL' hs' hsnc hBk (fun y => w R (μ y)) hv T hTpot
  have hdiv : ∀ k, -((e 0 k : ℝ) * mInt (Bk k) (fun i => (T i).pullback Subtype.val continuous_subtype_val)
      ((fun y => w R (μ y)) ∘ Subtype.val)) ≤ (e 0 k : ℝ) * C2 := by
    intro k
    rcases Nat.eq_zero_or_pos (e 0 k) with h0 | h0
    · simp [h0]
    · have h1 := hC2 R T hTmix k h0
      change -C2 ≤ mInt (Bk k) (fun i => (T i).pullback Subtype.val continuous_subtype_val)
        ((fun y => w R (μ y)) ∘ Subtype.val) at h1
      have he : (0 : ℝ) ≤ e 0 k := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 he
      linarith
  have hsum : -(∑ k, (e 0 k : ℝ) * mInt (Bk k) (fun i => (T i).pullback Subtype.val continuous_subtype_val)
      ((fun y => w R (μ y)) ∘ Subtype.val)) ≤ ∑ k, (e 0 k : ℝ) * C2 := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum (fun k _ => hdiv k)
  have hc1 := hC1 R T hTmix
  rw [e1, e2, e3, e4, e5, e6]
  linarith
end GlobalTheory.LogResBound
