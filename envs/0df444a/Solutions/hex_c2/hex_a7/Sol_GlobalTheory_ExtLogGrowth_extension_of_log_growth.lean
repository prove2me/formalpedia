-- Prove2me | solution 1 for GlobalTheory.ExtLogGrowth.extension_of_log_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:41:09.827947+00:00
-- url     : https://prove2.me/submissions/7a5b1baa-276d-440b-ac53-1d2ed206d6b6

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_8a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComplementOpenDenseStatement
import Definitions.hex_e7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothContinuousLimsupExtEqStatement
import Definitions.hex_84.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySmoothBoundPotentialStatement
import Definitions.hex_73.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperSemicontinuousLimsupExtStatement
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPotentialContinuousOnStatement
import Definitions.hex_ee.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshOfLocallyIsPshStatement
import Definitions.hex_60.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCongrOnStatement
import Definitions.hex_18.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionStatement
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_8a.hex_34.Thm_Formalism_L2_Pj_Crude_OrdGe_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_AmpleBasis_Extends_mul
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_BddArc_AbsSumAt_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_49.hex_81.Thm_GlobalTheory_FlagBundle_Par_mul
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FrameCmp_Rel_mul
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_FrameNormLie_Supp_mul
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_72.hex_bf.Thm_GlobalTheory_GeomConn_ReadOn_eventually
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_c0.hex_14.Thm_GlobalTheory_HTLat_OmegaRank_Corr_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_49.hex_60.Thm_GlobalTheory_HodgeTateStep_HasDlog_mul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_ProjModelDim_IsHolFamily_eventually
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_RelExp_HolAt_eventually
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_SS_ArcInf_Red_mul
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_mul
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_60.hex_99.Thm_GlobalTheory_Specialise_Specializes_mul
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_77.hex_f1.Thm_GlobalTheory_T_boundary_complement_open_dense
import Theorems.hex_5e.hex_05.Thm_GlobalTheory_T_boundary_smooth_bound_potential
import Theorems.hex_2f.hex_c8.Thm_GlobalTheory_T_chart_potential_continuous_on
import Theorems.hex_a0.hex_8f.Thm_GlobalTheory_T_isPsh_congr_divisor
import Theorems.hex_39.hex_4f.Thm_GlobalTheory_T_isPsh_of_locally_isPsh
import Theorems.hex_a9.hex_e4.Thm_GlobalTheory_T_smooth_continuous_limsup_ext_eq
import Theorems.hex_cf.hex_89.Thm_GlobalTheory_T_upperSemicontinuous_limsupExt
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_1e.hex_40.Thm_GlobalTheory_TorusElliptic_Rapid_mul
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_77.hex_55.Thm_GlobalTheory_UT_CoefField_HE_mul
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_UT_PhiOrder_Rep_mul
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_UT_SymFrame_GRep_mul
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_19.hex_14.Thm_GlobalTheory_ZH_FrameNorm_Reg_mul
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_ZH_PowSec_Reg_mul
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_0f.hex_e3.Thm_P2M_ReciprocityTheory_AnForm_M_FinHolAtlas_HoloOn_add__d08c6f9f8521
import Theorems.hex_78.hex_d4.Thm_P2M_ReciprocityTheory_AnForm_M_FinHolAtlas_SmoothOn_add__cc2e4aa96313
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_ac.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_BabaiCovering_cover
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open GlobalTheory GlobalTheory.ExtLogGrowth
open Filter Topology
open ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic
namespace GlobalTheory.ExtLogGrowth
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.Extension := by
  intro D Y _ _ _ A L s m W hB Θ u C₁ hΘ hu hpos hgr
  obtain ⟨hop, hde⟩ := GlobalTheory.T.boundary_complement_open_dense D Y A L s m W hB
  obtain ⟨hcont, heq⟩ := GlobalTheory.T.smooth_continuous_limsup_ext_eq D Y A (opn s) u hop hu
  have hloc : ∀ y : Y, ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ ∃ M : ℝ, ∀ y' ∈ O ∩ opn s, u y' ≤ M := by
    intro y
    by_cases hy : y ∈ opn s
    · have hca : ContinuousAt u y := hcont.continuousAt (hop.mem_nhds hy)
      obtain ⟨O, hO, hOo, hyO⟩ :=
        mem_nhds_iff.1 (hca.preimage_mem_nhds (Iio_mem_nhds (lt_add_one (u y))))
      exact ⟨O, hOo, hyO, u y + 1, fun y' hy' => (hO hy'.1).le⟩
    · obtain ⟨j, hj⟩ := A.cover y
      have hz0 : A.chart j y ∈ chartPart A j (Θ.U y) :=
        ⟨(A.chart j).map_source hj, by
          show (A.chart j).symm (A.chart j y) ∈ Θ.U y
          rw [(A.chart j).left_inv hj]; exact Θ.mem_U y⟩
      obtain ⟨V, hVo, hz0V, ⟨M, hM⟩, -⟩ := GlobalTheory.T.boundary_smooth_bound_potential D Y A L s m W hB Θ u C₁ hΘ hu hpos hgr y j _ hz0
        (by rwa [(A.chart j).left_inv hj])
      refine ⟨(A.chart j).source ∩ A.chart j ⁻¹' V, (A.chart j).isOpen_inter_preimage hVo,
        ⟨hj, hz0V⟩, M, ?_⟩
      rintro y' ⟨⟨hy's, hy'V⟩, hy'o⟩
      have := hM _ hy'V (by rwa [(A.chart j).left_inv hy's])
      rwa [(A.chart j).left_inv hy's] at this
  choose O hOo hyO M hM using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hOo
    (fun y _ => Set.mem_iUnion.2 ⟨y, hyO y⟩)
  have hbd : ∀ y ∈ opn s, u y ≤ ∑ y' ∈ t, |M y'| := by
    intro y hy
    obtain ⟨y', hy't, hyO'⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact (hM y' y ⟨hyO', hy⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (M i)) hy't))
  refine ⟨⟨_, hbd⟩, heq, ?_⟩
  intro x j
  have hvle : ∀ y, limsupExt (opn s) u y ≤ ((∑ y' ∈ t, |M y'| : ℝ) : EReal) := by
    intro y
    apply Filter.limsup_le_of_le (by isBoundedDefault)
    exact eventually_nhdsWithin_of_forall fun y' hy' => EReal.coe_le_coe_iff.2 (hbd y' hy')
  have hUo : IsOpen (chartPart A j (Θ.U x)) :=
    (A.chart j).isOpen_inter_preimage_symm (Θ.isOpen_U x)
  have hcompat : IsCompatChart A (A.chart j) := fun k => ⟨A.holo k j, A.holo j k⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z _
    exact (EReal.add_lt_top (EReal.coe_ne_top _) ((hvle _).trans_lt (EReal.coe_lt_top _)).ne).ne
  · intro z hz
    have hc : ContinuousWithinAt (fun z => ((2 * Θ.φ x ((A.chart j).symm z) : ℝ) : EReal))
        (chartPart A j (Θ.U x)) z :=
      continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
        ((continuousWithinAt_const.mul ((hΘ.1 x j).continuousOn z hz)))
    have hv : UpperSemicontinuousWithinAt (fun z => limsupExt (opn s) u ((A.chart j).symm z))
        (chartPart A j (Θ.U x)) z := by
      intro b hb
      have h1 := GlobalTheory.T.upperSemicontinuous_limsupExt Y (opn s) u ((A.chart j).symm z) b hb
      have h2 : Tendsto (A.chart j).symm (𝓝[chartPart A j (Θ.U x)] z) (𝓝 ((A.chart j).symm z)) :=
        ((A.chart j).continuousOn_symm z hz.1).mono_left (nhdsWithin_mono _ fun w hw => hw.1)
      exact h2.eventually h1
    refine hc.upperSemicontinuousWithinAt.add' hv ?_
    exact EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  · intro z hz
    rw [mem_closure_iff_nhds]
    intro T hT
    have hTU : T ∩ chartPart A j (Θ.U x) ∈ 𝓝 z := Filter.inter_mem hT (hUo.mem_nhds hz)
    have himg : (A.chart j).symm '' (T ∩ chartPart A j (Θ.U x)) ∈ 𝓝 ((A.chart j).symm z) :=
      (A.chart j).symm.image_mem_nhds hz.1 hTU
    obtain ⟨y, ⟨z', hz', rfl⟩, hyo⟩ := mem_closure_iff_nhds.1 (hde ((A.chart j).symm z)) _ himg
    refine ⟨z', hz'.1, hz'.2, ?_⟩
    show ((2 * Θ.φ x ((A.chart j).symm z') : ℝ) : EReal) + limsupExt (opn s) u ((A.chart j).symm z') ≠ ⊥
    rw [heq _ hyo, ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  · intro κ
    apply GlobalTheory.T.isPsh_of_locally_isPsh D _ _ hUo
    intro z₀ hz₀
    by_cases hy : (A.chart j).symm z₀ ∈ opn s
    · obtain ⟨hVo, -, -, hVpsh⟩ := GlobalTheory.T.chart_potential_continuous_on D Y A Θ u (opn s) x (A.chart j) hop hΘ hu hpos hcompat
      refine ⟨_, hVo, ⟨hz₀.1, hz₀.2, hy⟩, GlobalTheory.T.isPsh_congr_divisor D _ _ _ (hVpsh κ) ?_⟩
      intro w hw
      show _ = (max (((2 * Θ.φ x ((A.chart j).symm w) : ℝ) : EReal) + limsupExt (opn s) u ((A.chart j).symm w)) ((-κ : ℝ) : EReal)).toReal
      rw [heq _ hw.2.2, ← EReal.coe_add, ← (EReal.coe_strictMono.monotone).map_max, EReal.toReal_coe]
    · obtain ⟨V, hVo, hz₀V, -, hV⟩ := GlobalTheory.T.boundary_smooth_bound_potential D Y A L s m W hB Θ u C₁ hΘ hu hpos hgr x j z₀ hz₀ hy
      exact ⟨V, hVo, hz₀V, hV κ⟩
end GlobalTheory.ExtLogGrowth
