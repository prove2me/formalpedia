-- Prove2me | solution 1 for GlobalTheory.ReadModel.readModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T06:56:30.093638+00:00
-- url     : https://prove2.me/submissions/38621320-7bcb-4a8b-8570-8d3582cb37d3

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_c4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonRefinementModels
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_15.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopOfInduced
import Definitions.hex_39.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullback
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_6c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelMapSurjectiveBirationalStatement
import Definitions.hex_23.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqJAndIsClosed
import Definitions.hex_25.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightOfInducedBundleStatement
import Definitions.hex_cf.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricDegreeOfInducedBundleStatement
import Definitions.hex_5f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiPosIffOfInduced
import Definitions.hex_67.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPtHtShift
import Definitions.hex_b8.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithmeticVarietyCover
import Theorems.hex_1c.hex_5d.Thm_GlobalTheory_ReadModel_dominate2
import Theorems.hex_ac.hex_77.Thm_GlobalTheory_ReadModel_nefFib_shift
import Theorems.hex_d0.hex_2d.Thm_GlobalTheory_ReadModel_gdeg_shift
import Theorems.hex_12.hex_89.Thm_GlobalTheory_ReadModel_semiPos_shift_iff
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5a.hex_95.Thm_GlobalTheory_ArInt_nefFib_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_f5.hex_1c.Thm_GlobalTheory_DRFlag_IntStep_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_35.hex_ec.Thm_GlobalTheory_LineNorm_Glue_IsChart_pull
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_7d.hex_a2.Thm_GlobalTheory_MatchTerm_Cl_shift
import Theorems.hex_cc.hex_99.Thm_GlobalTheory_Mean4O_ArMod_finrank_pos
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_8b.hex_96.Thm_GlobalTheory_Published_ArCalc_arExists
import Theorems.hex_03.hex_1c.Thm_GlobalTheory_Published_ArCalc_arShift
import Theorems.hex_f4.hex_9d.Thm_GlobalTheory_Published_CycleHeights_arExists
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_fb.hex_c1.Thm_GlobalTheory_ShiftHt_isPtHt_shift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_1e.hex_1c.Thm_GlobalTheory_T_geometric_degree_of_induced_bundle
import Theorems.hex_72.hex_05.Thm_GlobalTheory_T_model_map_surjective_birational
import Theorems.hex_44.hex_cd.Thm_GlobalTheory_T_point_height_of_induced_bundle
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_6a.hex_69.Thm_GlobalTheory_TrueGeo_ArUniq_Reads_pull
import Theorems.hex_42.hex_18.Thm_GlobalTheory_TrueGeo_InducedPull_induced_pull
import Theorems.hex_f9.hex_5c.Thm_GlobalTheory_TrueGeo_InducedSemiPos_semiPos_iff_of_induced
import Theorems.hex_d9.hex_65.Thm_GlobalTheory_TrueGeo_NefFibUniq_nefFib_shift
import Theorems.hex_9a.hex_04.Thm_GlobalTheory_TrueGeo_ReadPts_eq_j_and_isClosed
import Theorems.hex_a6.hex_93.Thm_GlobalTheory_TrueGeo_arTop_of_induced
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_UU_ShiftExp_shift
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_1e.hex_65.Thm_GlobalTheory_ZH_Shift_shift
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_13.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_shift
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.TrueGeo GlobalTheory.ArInt ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.ProjVar
noncomputable section
open GlobalTheory GlobalTheory.ReadModel
namespace GlobalTheory.ReadModel
theorem _root_.solution : Hypotheses2 → HypothesesH → ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ), Y.dim = e →
    ∀ (A' : Adl (cxSt F) Y) (M M' : TrueGeo.Model Y) (L' : HermLB M'.p) (k : ℕ+) (cf : HeightOneSpectrum (𝓞 F) → ℝ),
    A'.Induced M' L' k cf →
    ∃ (X' : Scheme.{0}) (_ : IsIntegral X') (q : X' ⟶ Sp (𝓞 F)) (π : X' ⟶ M.X) (_ : π ≫ M.p = q) (H : HermLB q)
      (n d : ℕ), IsArithVar q e ∧ Surjective π ∧ π.residueDegree (genericPoint X') = d ∧ 0 < d ∧ 0 < n ∧
      H.IsSelfInter ((Module.finrank ℤ (𝓞 F) : ℝ) * d * (n : ℝ) ^ (e + 1) * A'.arTop) ∧
      gdeg H e = (Module.finrank ℤ (𝓞 F) : ℝ) * d * (n : ℝ) ^ e * A'.deg ∧
      (A'.SemiPos ↔ H.SemiPos e) ∧ (A'.NefFib ↔ NefFib H) ∧
      ∀ (y : Y.X) (x : X'), IsAlgPt x → π x = M.j y → IsPtHt H x (n * A'.ht y) := by
  intro hP2 hPH F _ _ Y e he A' M M' L' k cf hI
  have hC : GlobalTheory.Published.ArCalc := hP2.p4
  have hD : GlobalTheory.Published.ArDegree := hPH.deg
  subst he
  obtain ⟨M₁, L₁, k₁, cf₁, hI₁, hN₁⟩ : ∃ (M₁ : TrueGeo.Model Y) (L₁ : HermLB M₁.p) (k₁ : ℕ+)
      (cf₁ : HeightOneSpectrum (𝓞 F) → ℝ), A'.Induced M₁ L₁ k₁ cf₁ ∧ (A'.NefFib → NefFib L₁) := by
    by_cases h : A'.NefFib
    · obtain ⟨M₁, L₁, k₁, cf₁, h₁, h₂⟩ := h
      exact ⟨M₁, L₁, k₁, cf₁, h₁, fun _ => h₂⟩
    · exact ⟨M', L', k, cf, hI, fun h' => absurd h' h⟩
  obtain ⟨P, π, ρ, hπp, hπj, hρp, hρj⟩ := dominate2 F Y M M₁
  have hI₂ := GlobalTheory.TrueGeo.InducedPull.induced_pull F _ Y A' M₁ P ρ hρp hρj L₁ k₁ cf₁ hI₁
  haveI := P.ar.isIntegral
  obtain ⟨hsurj, hdeg⟩ := GlobalTheory.T.model_map_surjective_birational F Y P M π hπp hπj
  obtain ⟨a, ha⟩ : ∃ a, (L₁.pull ρ hρp).IsSelfInter a := by
    obtain ⟨h, hh⟩ := (hC.arExists _ P.X P.p _ P.ar).1 (L₁.pull ρ hρp)
    exact ⟨_, h, hh, rfl⟩
  have htop := (GlobalTheory.TrueGeo.arTop_of_induced hC hD F _ Y A' P (L₁.pull ρ hρp) k₁ cf₁ hI₂).2 a ha
  have hg := GlobalTheory.T.geometric_degree_of_induced_bundle hD F _ Y A' P (L₁.pull ρ hρp) k₁ cf₁ hI₂
  have hfr : (Module.finrank ℤ (𝓞 F) : ℝ) = (Module.finrank ℚ F : ℝ) := by
    rw [NumberField.RingOfIntegers.rank]
  have hF : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hN : (((k₁ : ℕ) * (A'.n : ℕ) : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨P.X, P.ar.isIntegral, P.p, π, hπp,
    (L₁.pull ρ hρp).shift (fun _ => ((k₁ : ℕ) * (A'.n : ℕ) : ℕ) * (∑ᶠ v, cf₁ v) / (Module.finrank ℚ F : ℝ))
      (fun _ => rfl), (k₁ : ℕ) * (A'.n : ℕ), 1, P.ar, hsurj, hdeg, one_pos, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · have := hC.arShift _ P.X P.p Y.dim P.ar (L₁.pull ρ hρp) a
      ((((k₁ : ℕ) * (A'.n : ℕ) : ℕ) : ℝ) * (∑ᶠ v, cf₁ v) / (Module.finrank ℚ F : ℝ)) ha
    convert this using 1
    rw [hg, htop, hfr]
    push_cast at hN ⊢
    field_simp
    ring
  · rw [gdeg_shift, hg]
    push_cast
    ring
  · exact (GlobalTheory.TrueGeo.InducedSemiPos.semiPos_iff_of_induced F _ Y A' P (L₁.pull ρ hρp) k₁ cf₁ hI₂).trans (semiPos_shift_iff _ _ _ _).symm
  · rw [nefFib_shift]
    refine ⟨fun h => ?_, fun h => ⟨P, L₁.pull ρ hρp, k₁, cf₁, hI₂, h⟩⟩
    have := M₁.ar.finite
    exact GlobalTheory.ArInt.nefFib_pull _ M₁.X P.X M₁.p P.p M₁.ar.isProjOver P.ar.isProjOver ρ hρp L₁ (hN₁ h)
  · intro y x hx hxy
    obtain ⟨rfl, hy⟩ := GlobalTheory.TrueGeo.ReadPts.eq_j_and_isClosed F Y P M π hπj y x hx hxy
    have h₁ := GlobalTheory.T.point_height_of_induced_bundle hC.arExists F _ Y A' P (L₁.pull ρ hρp) k₁ cf₁ hI₂ y hy
    have h₂ := GlobalTheory.ShiftHt.isPtHt_shift hC.arExists _ P.X P.p Y.dim P.ar (L₁.pull ρ hρp) _ _
      ((((k₁ : ℕ) * (A'.n : ℕ) : ℕ) : ℝ) * (∑ᶠ v, cf₁ v) / (Module.finrank ℚ F : ℝ)) hx h₁
    convert h₂ using 1
    push_cast
    ring
end GlobalTheory.ReadModel
