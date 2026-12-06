-- Prove2me | solution 1 for GlobalTheory.T.analyticFacts_of_thetaData_on_models
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:25:59.672057+00:00
-- url     : https://prove2.me/submissions/1a615b1b-658b-43d4-8a6b-c88c61a2e98d

import Mathlib
import Definitions.hex_15.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFactsOfThetaDataOnModels
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFactsOfThetaDataOnModelsStatement
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_63.hex_4d.Thm_Formalism_L2_PjFree_isUnf_ofPj
import Theorems.hex_cf.hex_81.Thm_GlobalTheory_ClosedDiscontinuity_propDisc_closed
import Theorems.hex_bb.hex_4d.Thm_GlobalTheory_Containment_division_one
import Theorems.hex_f0.hex_ce.Thm_GlobalTheory_Containment_eventually_diff
import Theorems.hex_40.hex_86.Thm_GlobalTheory_Containment_sp_le_span_fin
import Theorems.hex_02.hex_00.Thm_GlobalTheory_FrameMeasureClosed_extF_holds
import Theorems.hex_03.hex_af.Thm_GlobalTheory_FrameMeasureClosed_measure_statements
import Theorems.hex_b5.hex_8e.Thm_GlobalTheory_FramePotential_frame_potential_basic
import Theorems.hex_29.hex_db.Thm_GlobalTheory_FrameSumBound_frame_sum_bound
import Theorems.hex_d5.hex_ff.Thm_GlobalTheory_JetsPure_main
import Theorems.hex_16.hex_89.Thm_GlobalTheory_JetsPure_monomial_isBigO
import Theorems.hex_10.hex_d9.Thm_GlobalTheory_LeadIndep_lowest_degree
import Theorems.hex_17.hex_59.Thm_GlobalTheory_LeadIndep_mem_multiLt
import Theorems.hex_5a.hex_0c.Thm_GlobalTheory_LeadJets_cpt_zero
import Theorems.hex_f1.hex_ea.Thm_GlobalTheory_LeadJets_jets
import Theorems.hex_13.hex_d7.Thm_GlobalTheory_LeadJets_lact_one
import Theorems.hex_bb.hex_cf.Thm_GlobalTheory_LeadJets_mem_multiLt
import Theorems.hex_d8.hex_fa.Thm_GlobalTheory_LeadJets_nmat_zero_mem_Bor
import Theorems.hex_54.hex_ac.Thm_GlobalTheory_LeadJets_rmul_nmat_zero
import Theorems.hex_49.hex_09.Thm_GlobalTheory_ManyForms_card_multiLt_succ
import Theorems.hex_2b.hex_77.Thm_GlobalTheory_MinorRatioNear_minorRatio_near
import Theorems.hex_c4.hex_53.Thm_GlobalTheory_NormFactor_nfac_transform
import Theorems.hex_50.hex_a1.Thm_GlobalTheory_OrthNear_orthNear
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_PairUnfold_pairUnfold_of_unfold
import Theorems.hex_10.hex_24.Thm_GlobalTheory_PoincareAssembly_poinStatement_of
import Theorems.hex_62.hex_5a.Thm_GlobalTheory_PointSup_pointSup
import Theorems.hex_95.hex_02.Thm_GlobalTheory_Shares_DivOne_smoothWtG_contDiffOn
import Theorems.hex_9f.hex_91.Thm_GlobalTheory_Shares_DivOne_smoothWtG_levi
import Theorems.hex_a8.hex_52.Thm_GlobalTheory_Shares_VanDiv_leviO_phla_add_nsmul
import Theorems.hex_f6.hex_28.Thm_GlobalTheory_Shares_VanDiv_pnorm_mul_pow_sq
import Theorems.hex_4e.hex_c6.Thm_GlobalTheory_Shares_VanDiv_sp_le_span
import Theorems.hex_ae.hex_a5.Thm_GlobalTheory_Shares_WtDic_weights_dictionary
import Theorems.hex_a7.hex_4e.Thm_GlobalTheory_Shares_addL_zero_pts
import Theorems.hex_03.hex_c9.Thm_GlobalTheory_Shares_mem_sp_of_rdOnto
import Theorems.hex_35.hex_b5.Thm_GlobalTheory_Shares_rdg_s_apply
import Theorems.hex_b0.hex_9d.Thm_GlobalTheory_Shares_spanMem_ssgt_zero
import Theorems.hex_2a.hex_0b.Thm_GlobalTheory_Shares_sumParts_single
import Theorems.hex_bc.hex_96.Thm_GlobalTheory_Shares_sumParts_smul
import Theorems.hex_11.hex_5b.Thm_GlobalTheory_SkodaIter_step
import Theorems.hex_e8.hex_85.Thm_GlobalTheory_T_componentModelWeight_dimension_dictionary
import Theorems.hex_9d.hex_67.Thm_GlobalTheory_T_exists_algIndependent_coeffs_flatDatum
import Theorems.hex_48.hex_6d.Thm_GlobalTheory_T_finrank_lower_bound_cuspForm_vanishing_low_coeff
import Theorems.hex_99.hex_2d.Thm_GlobalTheory_T_normQuotientThetaFlat_attains_sup_off_common_zeros
import Theorems.hex_c8.hex_68.Thm_GlobalTheory_T_quotient_no_positive_max_off_common_zeros
import Theorems.hex_a4.hex_c9.Thm_GlobalTheory_T_singularMetricFreeDivisor_invariant_lower_bound
import Theorems.hex_0b.hex_24.Thm_GlobalTheory_T_singularMetricFreeDivisor_smooth_curvature
import Theorems.hex_60.hex_0d.Thm_GlobalTheory_T_square_integrable_singular_metric_order_one
import Theorems.hex_1a.hex_c8.Thm_GlobalTheory_Unfold_lintegral_unfold
import Theorems.hex_23.hex_b3.Thm_GlobalTheory_UnfoldComplex_unfold_integral
import Theorems.hex_9b.hex_dd.Thm_GlobalTheory_Up_DivCorePf_exists_extension
import Theorems.hex_9f.hex_47.Thm_GlobalTheory_Up_DivCorePf_isSec_mul
import Theorems.hex_c1.hex_3e.Thm_GlobalTheory_Up_DivCorePf_isSec_pow
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_Up_DivCorePf_poin_sum_mul
import Theorems.hex_6b.hex_73.Thm_GlobalTheory_Up_DivUpPf_s_diffOn
import Theorems.hex_61.hex_fa.Thm_GlobalTheory_UpperModel_exists_mul_ne
import Theorems.hex_c4.hex_a5.Thm_GlobalTheory_UpperModel_isBddSec_sum
import Theorems.hex_6c.hex_a3.Thm_GlobalTheory_UpperModel_pnorm_pos
import Theorems.hex_20.hex_73.Thm_GlobalTheory_UpperModel_s_xs
import Theorems.hex_75.hex_2b.Thm_GlobalTheory_UpperModel_zero_mem_OmF
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_03.hex_e6.Thm_GlobalTheory_differentiableOn_tsum_of_norm_le
import Theorems.hex_fd.hex_84.Thm_GlobalTheory_grpSep
import Theorems.hex_49.hex_ed.Thm_GlobalTheory_kaFrame
import Theorems.hex_14.hex_3c.Thm_GlobalTheory_kaUnfold_of_unfold_of_kappa
import Theorems.hex_3c.hex_e4.Thm_GlobalTheory_norm_le_sqrt_weight_near_orthonormal
import Theorems.hex_9b.hex_dd.Thm_GlobalTheory_poincare_sqIntegrable_fundSet
import Theorems.hex_93.hex_1d.Thm_GlobalTheory_reading_linearIndependent_and_injective
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_1d.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_s_xs_zero
import Theorems.hex_00.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_bchar_mul
import Theorems.hex_ba.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_bchar_oneF
import Theorems.hex_4a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_invF_mem
import Theorems.hex_51.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_isOpen_cell
import Theorems.hex_e2.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_luData_of
import Theorems.hex_83.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_assoc
import Theorems.hex_54.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_invF
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_oneF
import Theorems.hex_43.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_hgn_of
import Theorems.hex_02.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_zeros_null
import Theorems.hex_a0.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_chi_ne_zero
import Theorems.hex_fa.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_pnorm_orth
import Theorems.hex_a0.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_diff
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_45.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OmFConnStatement_holds
import Theorems.hex_4f.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_densF_continuousOn
import Theorems.hex_84.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_densF_pos
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_hol_comp
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_81.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_levi_rh_nonneg
import Theorems.hex_8b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_lact
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_48.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_gram_lact
import Theorems.hex_80.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_RhGradFStatement_holds
import Theorems.hex_67.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_bigCellStatement_holds
import Theorems.hex_a7.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_exhaustG_holds
import Theorems.hex_0a.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_fundSet_holds
import Theorems.hex_df.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_interpStatement_holds
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds
import Theorems.hex_d1.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_onto_of
import Theorems.hex_70.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bchar_add
import Theorems.hex_f5.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_zero
import Theorems.hex_72.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_pnorm_nonneg
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
import Theorems.hex_1d.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_bOf_mem
import Theorems.hex_84.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_ortho_bOf
import Theorems.hex_4a.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_siegelSpaceAlgebra_holds
import Theorems.hex_b3.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_readings_holomorphic_cuspForms
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
section Rec
variable {K : Type} [Field K] [NumberField K] (eO : 𝓞 K ≃+* D.what₂.O)
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra (𝓞 K) (R j)]
  [∀ j, IsScalarTower (𝓞 K) K (R j)] (C : ∀ j, WeightFamilies.Wt D j → Submodule K (R j))
omit [NumberField K] [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)]
end Rec
end Formalism.L2.Pj
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.Shares
theorem spanMem_rdR {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (u : WeightFamilies.Wt D j)
    (F : (recB h.toLawsCore).Cusp j u) (k : (T.U j T.σ₀).Comp) :
    rdR h j F k ∈ ((T.U j T.σ₀).X k).SSgt (laR T j u k) 0 := by
  have hF : F.1 ∈ T.C j u := by
    rw [← cutR_eq T.C hj]; exact F.2
  exact spanMem_ssgt_zero _ _
    (ReciprocityTheory.ChartRestriction.G.PullbackSections.readings_holomorphic_cuspForms (U := T.U j) siegelSpaceAlgebra_holds T.good_σ₀ (wtA u) u.n ⟨F.1, hF⟩ k)
end GlobalTheory.Shares
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.Shares
theorem span_readings_components : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ u : WeightFamilies.Wt D j, (∀ g ∈ R.sp u Set.univ, ∃ f : ∀ k : (T.U j T.σ₀).Comp, Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ, (∀ k, f k ∈ ((T.U j T.σ₀).X k).SSgt (laR T j u k) 0) ∧ ∀ y, g y = f (e y).1 (e y).2.1) ∧ (∀ (A : ∀ k : (T.U j T.σ₀).Comp, Set (Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ)) (s : Set ((recB h.toLawsCore).Cusp j u)), OntoBy h j u A s → ∀ f : ∀ k : (T.U j T.σ₀).Comp, Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ, (∀ k, f k ∈ A k) → (fun y => f (e y).1 (e y).2.1) ∈ R.sp u s) ∧ ∀ (F : (recB h.toLawsCore).Cusp j u) (k : (T.U j T.σ₀).Comp), rdR h j F k ∈ ((T.U j T.σ₀).X k).SSgt (laR T j u k) 0 := by
  intro D T h j hj n R e hR u
  refine ⟨fun g hg => ?_, fun A s hA f hf => ?_, fun F k => spanMem_rdR h j hj u F k⟩
  · unfold Rdg.sp at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨F, -, rfl⟩ := hg
      exact ⟨fun k => rdR h j F k, fun k => spanMem_rdR h j hj u F k, fun y => hR.2 u F y⟩
    | zero =>
      exact ⟨fun _ => 0, fun k => (siegelSpaceAlgebra_holds _ _ (laR T j u k) (laR T j u k) 0).2.2.1.1, fun _ => rfl⟩
    | add g g' _ _ hg hg' =>
      obtain ⟨f, hf, e1⟩ := hg
      obtain ⟨f', hf', e2⟩ := hg'
      refine ⟨fun k => f k + f' k,
        fun k => (siegelSpaceAlgebra_holds _ _ (laR T j u k) (laR T j u k) 0).2.2.1.2.1 _ (hf k) _ (hf' k), fun y => ?_⟩
      simp only [Pi.add_apply, e1, e2]
    | smul a g _ hg =>
      obtain ⟨f, hf, e1⟩ := hg
      refine ⟨fun k => a • f k,
        fun k => (siegelSpaceAlgebra_holds _ _ (laR T j u k) (laR T j u k) 0).2.2.1.2.2 a _ (hf k), fun y => ?_⟩
      simp only [Pi.smul_apply, e1]
  · obtain ⟨m, a, F, hF, hsum⟩ := hA f hf
    have : (fun y => f (e y).1 (e y).2.1) = ∑ i, a i • R.ev ((recPlusN h j hj n).inc u (F i)) := by
      funext y
      rw [hsum _ _ (e y).2.2, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, hR.2 u (F i) y, smul_eq_mul]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨F i, hF i, rfl⟩)
end GlobalTheory.Shares
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.mem_span_cuspReadings_iff_components : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ u : WeightFamilies.Wt D j, (∀ g ∈ R.sp u Set.univ, ∃ f : ∀ k : (T.U j T.σ₀).Comp, Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ, (∀ k, f k ∈ ((T.U j T.σ₀).X k).SSgt (laR T j u k) 0) ∧ ∀ y, g y = f (e y).1 (e y).2.1) ∧ (∀ (A : ∀ k : (T.U j T.σ₀).Comp, Set (Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ)) (s : Set ((recB h.toLawsCore).Cusp j u)), OntoBy h j u A s → ∀ f : ∀ k : (T.U j T.σ₀).Comp, Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ, (∀ k, f k ∈ A k) → (fun y => f (e y).1 (e y).2.1) ∈ R.sp u s) ∧ ∀ (F : (recB h.toLawsCore).Cusp j u) (k : (T.U j T.σ₀).Comp), rdR h j F k ∈ ((T.U j T.σ₀).X k).SSgt (laR T j u k) 0 := by
  first | exact @GlobalTheory.Shares.span_readings_components | exact GlobalTheory.Shares.span_readings_components | (intros; apply GlobalTheory.Shares.span_readings_components <;> assumption)
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open Filter Asymptotics
namespace GlobalTheory.UpperModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem exists_comb {X : Data E r} {Xa : ArchInM X} (Fl : FlatM X Xa) (e m : ℕ)
    (f : Fin m → Frame X.Ψ r → ℂ) (hf : ∀ q, DifferentiableOn ℂ (f q) X.dom)
    (hm : Fl.δ * (e + nd X).choose (nd X) < m) :
    ∃ u : Fin m → ℂ, u ≠ 0 ∧ ∀ j, (fun z : V (nd X) => ∑ q, u q * f q (cpt X (Fl.xs j) z))
      =O[𝓝 0] fun z => ‖z‖ ^ (e + 1) := by
  classical
  have hj := fun q => LeadJets.jets (T := e) (a0 := e + 1) (U := fun j => OmF X (Fl.xs j))
    (f := fun j z => f q (cpt X (Fl.xs j) z))
    (w := fun j z => Fl.w0 (cpt X (Fl.xs j) z)) (s := fun j z k => Fl.s k (cpt X (Fl.xs j) z))
    (t := fun j _ k => if k = j then 1 else 0) le_rfl
    (fun j => OntoB.isOpen_OmF X _)
    (fun j => zero_mem_OmF (Fl.xs_mem j))
    (fun j => OntoB.hol_comp X _ (hf q))
    (fun j => OntoB.hol_comp X _ Fl.weightForm_vanishes.1.1.1.1)
    (fun j k => OntoB.hol_comp X _ (Fl.s_van k).1.1.1.1)
    (fun j k => differentiableOn_const _)
    (fun j => by simpa only [LeadJets.cpt_zero] using Fl.w0_ne j)
    (fun j k => by simpa only [LeadJets.cpt_zero] using s_xs Fl j k)
    Fl.coord
    (fun v => ⟨v, fun j => by simp⟩)
  choose cc hcc using hj
  let v : Fin m → (Fin Fl.δ × multiLt (nd X) (e + 1) → ℂ) := fun q p => cc q p.2.1 p.1
  have hdep : ¬ LinearIndependent ℂ v := fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, ManyForms.card_multiLt_succ] at this
    omega
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hu' : ∀ α ∈ multiLt (nd X) (e + 1), ∀ k, ∑ q, u q * cc q α k = 0 := fun α hα k => by
    simpa [v] using congrFun hu (k, ⟨α, hα⟩)
  refine ⟨u, fun h => hi (by simp [h]), fun j => ?_⟩
  have hz : ∀ (s : Fin (nd X) → ℂ) (w : ℂ) (t : Fin Fl.δ → ℂ),
      ∑ q, u q * LeadJets.leadVal s w t e (e + 1) (cc q) = 0 := fun s w t => by
    unfold LeadJets.leadVal
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul, hu' α hα k, zero_mul]
  have hsum := IsBigO.sum (s := Finset.univ) fun q _ => (hcc q j).const_mul_left (u q)
  refine hsum.congr_left fun z => ?_
  simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, hz, sub_zero]
end GlobalTheory.UpperModel
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open Filter Asymptotics
namespace GlobalTheory.UpperModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem exists_s_ne {X : Data E r} {Xa : ArchInM X} (Fl : FlatM X Xa) :
    ∃ k, ∃ x ∈ X.dom, Fl.s k x ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨x, hx, -⟩ := Xa.et_ne
  obtain ⟨j, -⟩ := (Fl.S_eq x hx).1 fun k => h k x hx
  apply Fl.coord j
  have hev : (fun z : V (nd X) => (WithLp.toLp 2 fun k =>
      Fl.s k (cpt X (Fl.xs j) z) / Fl.w0 (cpt X (Fl.xs j) z) : V (nd X))) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [(OntoB.isOpen_OmF X (Fl.xs j)).mem_nhds (zero_mem_OmF (Fl.xs_mem j))] with z hz
    ext k
    simp [h k _ hz]
  rw [hev.fderiv_eq, fderiv_const_apply]
  have hn := Xa.n_ge
  haveI : Nonempty (Fin (nd X)) := ⟨⟨0, by omega⟩⟩
  have := LinearMap.det_zero' (EuclideanSpace.basisFun (Fin (nd X)) ℂ).toBasis
  simpa [ContinuousLinearMap.det] using this
end GlobalTheory.UpperModel
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open Filter Asymptotics
namespace GlobalTheory.UpperModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem upper : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (m : ℕ) (f : Fin m → Frame X.Ψ r → ℂ), (∀ q, X.IsBddSec (Xa.Fp + Xa.T • Xa.L) (f q)) → (∀ u : Fin m → ℂ, (∀ x ∈ X.dom, ∑ q, u q * f q x = 0) → u = 0) → m ≤ Fl.δ * (Xa.T + 2 * nd X + 6).choose (nd X) := by
  intro E _ _ _ r X Xa Fl m f hf hind
  by_contra hm
  obtain ⟨u, hu, hO⟩ := exists_comb Fl (Xa.T + nd X + 6) m f (fun q => (hf q).1.1) (by
    rw [show Xa.T + nd X + 6 + nd X = Xa.T + 2 * nd X + 6 by ring]; omega)
  have hg := isBddSec_sum X hf u
  have hg0 : ∃ x ∈ X.dom, ∑ q, u q * f q x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (hind u h)
  obtain ⟨k, hk⟩ := exists_s_ne Fl
  have d1 := hg.1.1
  have d2 := Xa.secondTheta_vanishes.1.1.1.1
  have d3 := Xa.firstTheta_vanishes.1.1.1.1
  have d4 := Xa.et_sec.1
  have d5 := (Fl.s_van k).1.1.1.1
  obtain ⟨x, hx, hne⟩ := exists_mul_ne (((d1.mul d2).mul d3).mul d4) d5
    (exists_mul_ne ((d1.mul d2).mul d3) d4 (exists_mul_ne (d1.mul d2) d3
      (exists_mul_ne d1 d2 hg0 Xa.secondTheta_ne_zero) Xa.firstTheta_ne_zero) Xa.et_ne) hk
  simp only [Pi.mul_apply, ne_eq, mul_eq_zero, not_or] at hne
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hne
  obtain ⟨x0, hx0, hs0, hpos, hmax⟩ := GlobalTheory.T.normQuotientThetaFlat_attains_sup_off_common_zeros E r X Xa Fl _ hg hO ⟨x, hx, by
    have p1 := pnorm_pos X (Xa.Fp + Xa.T • Xa.L) (P := fun x => ∑ q, u q * f q x) hx h1
    have p2 := pnorm_pos X ((nd X + 4) • Xa.L - Xa.Fp) hx h2
    have p3 := pnorm_pos X (2 • Xa.L - Xa.de) hx h3
    have p4 := pnorm_pos X ((Xa.i * (Xa.g0 / 2)) • Xa.de) hx h4
    have p5 : 0 < ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ _, pow_pos (pnorm_pos X _ hx h5) 2⟩
    positivity⟩
  exact GlobalTheory.T.quotient_no_positive_max_off_common_zeros E r X Xa Fl _ hg.1 x0 hx0 hs0 hpos hmax
end GlobalTheory.UpperModel
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.UpperRecord
theorem finrank_le_of_parts {Y ι : Type} {Z : ι → Type} (V : Submodule ℂ (Y → ℂ)) (e : Y ≃ Σ k, Z k)
    (d : ι → ℕ) (C δ : ℕ) (en : Fin δ ≃ Σ k, Fin (d k))
    (hb : ∀ (k : ι) (m : ℕ) (g : Fin m → V),
      LinearIndependent ℂ (fun q (z : Z k) => (g q).1 (e.symm ⟨k, z⟩)) → m ≤ d k * C) :
    Module.finrank ℂ V ≤ δ * C := by
  classical
  let ρ : ∀ k, V →ₗ[ℂ] (Z k → ℂ) := fun k =>
    (LinearMap.funLeft ℂ ℂ fun z : Z k => e.symm ⟨k, z⟩).comp V.subtype
  have hr : ∀ k, Module.rank ℂ (LinearMap.range (ρ k)) ≤ (d k * C : ℕ) := fun k => by
    refine rank_le fun s hs => ?_
    have hs' := (hs.comp s.equivFin.symm s.equivFin.symm.injective).map' (LinearMap.range (ρ k)).subtype
      (Submodule.ker_subtype _)
    choose g hg using fun q : Fin s.card => (s.equivFin.symm q).1.2
    refine hb k s.card g ?_
    have heq : (fun q (z : Z k) => (g q).1 (e.symm ⟨k, z⟩)) = _ := funext hg
    rw [heq]
    exact hs'
  have hfin : ∀ k, Module.Finite ℂ (LinearMap.range (ρ k)) := fun k =>
    Module.rank_lt_aleph0_iff.1 ((hr k).trans_lt (Cardinal.natCast_lt_aleph0))
  have hfr : ∀ k, Module.finrank ℂ (LinearMap.range (ρ k)) ≤ d k * C := fun k =>
    Module.finrank_le_of_rank_le (hr k)
  let s : Finset ι := Finset.univ.image fun q => (en q).1
  have hs : ∀ k, k ∉ s → d k = 0 := fun k hk => by
    by_contra h0
    exact hk (Finset.mem_image.2 ⟨en.symm ⟨k, ⟨0, Nat.pos_of_ne_zero h0⟩⟩, Finset.mem_univ _, by simp⟩)
  let Φ : V →ₗ[ℂ] (∀ k : s, LinearMap.range (ρ k)) := LinearMap.pi fun k => (ρ k).rangeRestrict
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hk : ∀ k, ρ k g = 0 := fun k => by
      by_cases hk : k ∈ s
      · exact congrArg Subtype.val (congrFun hg ⟨k, hk⟩)
      · have h0 : Module.finrank ℂ (LinearMap.range (ρ k)) = 0 := by
          have := hfr k
          rw [hs k hk] at this
          omega
        have := Submodule.finrank_eq_zero.1 h0
        exact (Submodule.eq_bot_iff _).1 this _ ⟨g, rfl⟩
    ext y
    have := congrFun (hk (e y).1) (e y).2
    simpa [ρ, LinearMap.funLeft_apply] using this
  have hsum : ∑ k : s, d k ≤ δ := by
    have hinj : Function.Injective fun p : Σ k : s, Fin (d k) => en.symm ⟨p.1.1, p.2⟩ := by
      rintro ⟨⟨k, hk⟩, a⟩ ⟨⟨k', hk'⟩, a'⟩ hp
      have := en.symm.injective hp
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 this
      obtain rfl := eq_of_heq h2
      rfl
    simpa using Fintype.card_le_of_injective _ hinj
  calc Module.finrank ℂ V ≤ Module.finrank ℂ (∀ k : s, LinearMap.range (ρ k)) :=
        LinearMap.finrank_le_finrank_of_injective hΦ
    _ = ∑ k : s, Module.finrank ℂ (LinearMap.range (ρ k)) := Module.finrank_pi_fintype ℂ
    _ ≤ ∑ k : s, d k * C := Finset.sum_le_sum fun k _ => hfr k
    _ = (∑ k : s, d k) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ δ * C := Nat.mul_le_mul_right _ hsum
end GlobalTheory.UpperRecord
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.UpperRecord
theorem upper : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ (N : ℕ) (wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (c1 : ℝ) (A : ArchAt h j w wF Tn c1) (t : Idx D j N → ℂ) (Fl : FlatAt h j A t) (δ : ℕ) (xs : Fin δ → R.Y) (en : Fin δ ≃ Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ), (∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩) → Module.finrank ℂ (R.sp (addL wF wL Tn) Set.univ) ≤ δ * (Tn + 2 * WeightFamilies.dimY D j + 6).choose (WeightFamilies.dimY D j) := by
  intro D T h j hj n R e hR N wL wF w Tn c1 A t Fl δ xs en _
  refine finrank_le_of_parts _ e (fun k => (Fl.Fl k).δ) _ δ en fun k m g hg => ?_
  choose f hf hgf using fun q => (GlobalTheory.T.mem_span_cuspReadings_iff_components D T h j hj n R e hR (addL wF wL Tn)).1 (g q).1 (g q).2
  have hw := (GlobalTheory.T.componentModelWeight_dimension_dictionary D T h j hj k).2.2.1 wF wL Tn
  have := GlobalTheory.UpperModel.upper _ _ _ (A.Xa k) (Fl.Fl k) m (fun q => f q k) (fun q => by
    rw [A.hF, A.hL, A.hT, ← hw]
    exact (hf q k).1.1) (fun u hu => by
    funext q
    refine Fintype.linearIndependent_iff.1 hg u ?_ q
    funext z
    have := hu z.1 z.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hgf q, e.apply_symm_apply])
  rwa [A.hT, A.dim] at this
end GlobalTheory.UpperRecord
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.archimedean_flat_decomposition_indexing : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ (N : ℕ) (wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (c1 : ℝ) (A : ArchAt h j w wF Tn c1) (t : Idx D j N → ℂ) (Fl : FlatAt h j A t) (δ : ℕ) (xs : Fin δ → R.Y) (en : Fin δ ≃ Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ), (∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩) → Module.finrank ℂ (R.sp (addL wF wL Tn) Set.univ) ≤ δ * (Tn + 2 * WeightFamilies.dimY D j + 6).choose (WeightFamilies.dimY D j) := by
  first | exact @GlobalTheory.UpperRecord.upper | exact GlobalTheory.UpperRecord.upper | (intros; apply GlobalTheory.UpperRecord.upper <;> assumption)
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private theorem bchar_ne_zero_of_mem_bor_torus_haar_measure (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (la : _root_.ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r)
    {b : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r} (hb : b ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor X.Ψ r) : _root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la b ≠ 0 := by
  intro h
  have hmul := _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.bchar_mul X la hb (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF_mem X hb)
  rw [_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.rmul_invF X hb, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.bchar_oneF X la, h, zero_mul] at hmul
  exact one_ne_zero hmul
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private theorem continuousAt_bchar_of_ne_zero (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (la : _root_.ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r)
    {b : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r} (hb : _root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la b ≠ 0) :
    ContinuousAt (fun c : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r => _root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la c) b := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.bchar at hb ⊢
  refine tendsto_finset_prod _ fun τ _ => tendsto_finset_prod _ fun i _ => ?_
  have hne : b τ i i ≠ 0 ∨ 0 ≤ la τ i := by
    by_cases h0 : la τ i = 0
    · exact Or.inr h0.ge
    · left
      intro hz
      apply hb
      refine Finset.prod_eq_zero (Finset.mem_univ τ) (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      rw [hz, zero_zpow _ h0]
  have hc : Continuous fun c : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r => c τ i i :=
    (continuous_apply i).comp ((continuous_apply i).comp (continuous_apply τ))
  exact hc.continuousAt.zpow₀ _ hne
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
private theorem rmul_lact_comm {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (γ : GL (Fin r) E)
    (x b : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r) : _root_.ReciprocityTheory.ChartRestriction.G.FD.rmul (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ x) b = _root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x b) := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.rmul _root_.ReciprocityTheory.ChartRestriction.G.FD.lact
  funext τ
  exact Matrix.mul_assoc ((γ : Matrix (Fin r) (Fin r) E).map (τ : E →+* ℂ)) (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ)
    (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat b τ)
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
private theorem cpt_lact_eq_lact_cpt {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (γ : GL (Fin r) E)
    (x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r) (z : _root_.ReciprocityTheory.L2DbarEstimates.V (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.nd X)) :
    _root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ x) z = _root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X x z) := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt
  exact rmul_lact_comm X γ x _
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private theorem differentiable_lact' (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (γ : GL (Fin r) E) :
    Differentiable ℂ (fun x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r => _root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ x) := by
  refine differentiable_pi.2 fun τ => differentiable_pi.2 fun i => differentiable_pi.2 fun j => ?_
  simp only [_root_.ReciprocityTheory.ChartRestriction.G.FD.lact, _root_.ReciprocityTheory.ChartRestriction.G.FD.mat, Matrix.mul_apply, Matrix.of_apply]
  fun_prop
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
private theorem isOrth_lact_of_isOrth {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ)
    {x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r} (hx : _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x) : _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ x) := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth at hx ⊢
  intro τ
  rw [_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.gram_lact X hγ]
  exact hx τ
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private theorem lact_lact_eq_lact_mul' (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (γ δ : GL (Fin r) E) (x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r) :
    _root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact δ x) = _root_.ReciprocityTheory.ChartRestriction.G.FD.lact (γ * δ) x := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.lact
  funext τ
  show ((γ : Matrix (Fin r) (Fin r) E).map (τ : E →+* ℂ)) *
      (((δ : Matrix (Fin r) (Fin r) E).map (τ : E →+* ℂ)) * _root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ) =
      (((γ * δ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map (τ : E →+* ℂ)) * _root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, Units.val_mul]
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private theorem lact_one_apply (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r) :
    _root_.ReciprocityTheory.ChartRestriction.G.FD.lact (1 : GL (Fin r) E) x = x := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.lact
  funext τ
  show (((1 : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map (τ : E →+* ℂ)) * _root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ =
      _root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ
  rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
private theorem norm_chi_eq_one_of_mem_gamma {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (la : _root_.ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r)
    {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) : ‖X.χ la γ‖ = 1 := by
  obtain ⟨n, hn, h⟩ := X.χ_fin la
  have hpow : ‖X.χ la γ‖ ^ n = 1 := by rw [← norm_pow, h γ hγ, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 hpow
end GlobalTheory.PoinHol
end
section
namespace GlobalTheory.PoinHol
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem _root_.GlobalTheory.PoinHol.poin_summable_isBddSec :
    (∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] (ι : Type) (U : Set H) (f : ι → H → ℂ) (u : ι → ℝ), IsOpen U → (∀ i, DifferentiableOn ℂ (f i) U) → Summable u → (∀ i, ∀ x ∈ U, ‖f i x‖ ≤ u i) → DifferentiableOn ℂ (fun x => ∑' i, f i x) U) → (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.NfacRmulStatement (E := E) ∧ _root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.NfacLactStatement (E := E) ∧ _root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.PnormInvStatement (E := E)) → (∀ (r : ℕ) (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (la : _root_.ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (κ : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r → ℝ) (P : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r → ℂ), _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsBEq X la P → (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x ∈ X.dom, ∑' γ : X.Γ, ENNReal.ofReal (Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x))) ≤ C) → (∃ ρ C : ℝ, 0 < ρ ∧ ∀ x, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x → ∀ z : _root_.ReciprocityTheory.L2DbarEstimates.V (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.nd X), ‖z‖ < ρ → _root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X x z ∈ X.dom ∧ ‖P (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X x z)‖ ≤ C * Real.sqrt (κ x)) → (∀ x ∈ X.dom, Summable fun γ : X.Γ => ‖(X.χ la γ.1)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x)‖) ∧ X.IsBddSec la (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P)) := by
  intro hWeier hstat r X la κ P hP hκsum hloc
  have hPnorm := hstat.2.2
  obtain ⟨ρ, C, hρ, hl⟩ := hloc
  obtain ⟨C₁, hC₁, hC₁b⟩ := hκsum
  have hsq : ∀ x ∈ X.dom, Summable (fun γ : X.Γ => Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x))) ∧
      ∑' γ : X.Γ, Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x)) ≤ C₁.toReal := by
    intro x hx
    have hne : ∑' γ : X.Γ, ENNReal.ofReal (Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x))) ≠ ⊤ :=
      ((hC₁b x hx).trans_lt hC₁).ne
    have hS := ENNReal.summable_toReal hne
    simp only [ENNReal.toReal_ofReal, Real.sqrt_nonneg] at hS
    refine ⟨hS, ?_⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hC₁.ne,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.sqrt_nonneg _) hS]
    exact hC₁b x hx
  have horth : ∀ x, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x → ∀ γ : X.Γ,
      ‖P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x)‖ ≤ max C 0 * Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x)) := by
    intro x hx γ
    have h := (hl _ (isOrth_lact_of_isOrth X γ.2 hx) 0 (by rwa [norm_zero])).2
    rw [_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IW.cpt_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hlocal : ∀ x ∈ X.dom, ∃ t : Set (_root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r), IsOpen t ∧ x ∈ t ∧ t ⊆ X.dom ∧
      ∃ u : X.Γ → ℝ, Summable u ∧
        ∀ γ : X.Γ, ∀ y ∈ t, ‖(X.χ la γ.1)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 y)‖ ≤ u γ := by
    intro x hx
    have hb : _root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor X.Ψ r := _root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf_mem X hx
    have hx'o : _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)) := _root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.ortho_bOf X hx
    have hx'd : _root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x) ∈ X.dom := _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.dom_rmul X hx hb
    have hc : _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF X (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x) ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor X.Ψ r := _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF_mem X hb
    have hxc : x = _root_.ReciprocityTheory.ChartRestriction.G.FD.rmul (_root_.ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)) 0)
        (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF X (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)) := by
      rw [_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IW.cpt_zero, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.rmul_assoc, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.rmul_invF X hb, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.rmul_oneF]
    obtain ⟨D⟩ := _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.luData_of _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.lu_holds X _ hx'o
    have huniq := D.uniq 0 (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IW.zero_mem_OmF X _ hx'o) _ hc
    rw [← hxc] at huniq
    have hcell : x ∈ _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.cell D := ⟨hx, huniq.1⟩
    have hmem : _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.cell D ∈ 𝓝 x := (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.isOpen_cell D).mem_nhds hcell
    have hzc : ContinuousAt D.zOf x := (D.hz.differentiableAt hmem).continuousAt
    have hbc : ContinuousAt D.bOf x := (D.hb.differentiableAt hmem).continuousAt
    have hchar : ContinuousAt (fun y => _root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la (D.bOf y)) x := by
      have h := continuousAt_bchar_of_ne_zero X la (bchar_ne_zero_of_mem_bor_torus_haar_measure X la hc)
      rw [← huniq.2.2] at h
      exact h.comp hbc
    have h1 : ∀ᶠ y in 𝓝 x, ‖D.zOf y‖ < ρ := by
      filter_upwards [hzc.eventually (Metric.ball_mem_nhds (D.zOf x) hρ)] with y hy
      rwa [huniq.2.1, dist_zero_right] at hy
    have h2 : ∀ᶠ y in 𝓝 x,
        ‖_root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la (D.bOf y)‖ < ‖_root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF X (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x))‖ + 1 := by
      filter_upwards [hchar.eventually (Metric.ball_mem_nhds _ one_pos)] with y hy
      rw [dist_eq_norm, huniq.2.2] at hy
      have := norm_sub_norm_le (_root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la (D.bOf y)) (_root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF X (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)))
      linarith
    obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 ((Filter.eventually_of_mem hmem fun y hy => hy).and (h1.and h2))
    refine ⟨t, hto, hxt, fun y hy => (ht y hy).1.1, fun γ =>
      (‖_root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF X (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x))‖ + 1) *
        (max C 0 * Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x))))),
      ((hsq _ hx'd).1.mul_left _).mul_left _, ?_⟩
    intro γ y hy
    obtain ⟨⟨hyd, hyΔ⟩, hyz, hyb⟩ := ht y hy
    obtain ⟨-, hbB, hsplit⟩ := D.split y hyd hyΔ
    have hl' := hl _ (isOrth_lact_of_isOrth X γ.2 hx'o) (D.zOf y) hyz
    rw [cpt_lact_eq_lact_cpt] at hl'
    rw [norm_mul, norm_inv, norm_chi_eq_one_of_mem_gamma X la γ.2, inv_one, one_mul, hsplit,
      ← rmul_lact_comm, hP.2 _ hl'.1 _ hbB, norm_mul]
    exact mul_le_mul hyb.le (hl'.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.sqrt_nonneg _))) (norm_nonneg _) (by positivity)
  have hsumm : ∀ x ∈ X.dom, Summable fun γ : X.Γ => ‖(X.χ la γ.1)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 x)‖ := by
    intro x hx
    obtain ⟨t, -, hxt, -, u, hu, hbd⟩ := hlocal x hx
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => hbd γ x hxt) hu
  have hdiff : DifferentiableOn ℂ (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P) X.dom := by
    intro x hx
    obtain ⟨t, hto, hxt, htd, u, hu, hbd⟩ := hlocal x hx
    have h := hWeier (_root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r) X.Γ t (fun γ y => (X.χ la γ.1)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 y)) u hto
      (fun γ => ((hP.1.comp (differentiable_lact' X γ.1).differentiableOn
        (fun y hy => _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.dom_lact X γ.2 (htd hy))).const_mul _)) hu hbd
    exact ((h x hxt).differentiableAt (hto.mem_nhds hxt)).differentiableWithinAt
  have hrmul : ∀ x ∈ X.dom, ∀ b ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.Bor X.Ψ r,
      _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x b) = _root_.ReciprocityTheory.ChartRestriction.G.FD.bchar la b * _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P x := by
    intro x hx b hb
    unfold _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin
    rw [← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    rw [← rmul_lact_comm, hP.2 _ (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.dom_lact X γ.2 hx) b hb]
    ring
  have hlact : ∀ γ ∈ X.Γ, ∀ x ∈ X.dom,
      _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ x) = X.χ la γ * _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P x := by
    intro γ0 hγ0 x hx
    unfold _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin
    rw [← tsum_mul_left]
    conv_rhs => rw [← (Equiv.mulRight (⟨γ0, hγ0⟩ : X.Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    simp only [Equiv.coe_mulRight, Subgroup.coe_mul, Subgroup.coe_mk]
    rw [lact_lact_eq_lact_mul', X.χ_mul la γ γ.2 γ0 hγ0, mul_inv]
    have h0 := _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IC.chi_ne_zero X la hγ0
    calc _ = X.χ la γ0 * (X.χ la γ0)⁻¹ *
          ((X.χ la γ)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact ((γ : GL (Fin r) E) * γ0) x)) := by
          rw [mul_inv_cancel₀ h0, one_mul]
      _ = _ := by ring
  have hsec : X.IsSec la (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P) := ⟨hdiff, hrmul, hlact⟩
  refine ⟨hsumm, hsec, max C 0 * C₁.toReal, fun x hx => ?_⟩
  have hb := _root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf_mem X hx
  have hinv := hPnorm r X la (_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P) hsec 1 X.Γ.one_mem x hx _ hb
  rw [lact_one_apply] at hinv
  rw [← hinv, _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IC.pnorm_orth X la _ (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.ortho_bOf X hx)]
  have hx'd : _root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x) ∈ X.dom := _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.dom_rmul X hx hb
  obtain ⟨hS, hSle⟩ := hsq _ hx'd
  have hle : ∀ γ : X.Γ, ‖(X.χ la γ.1)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)))‖ ≤
      max C 0 * Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)))) := by
    intro γ
    rw [norm_mul, norm_inv, norm_chi_eq_one_of_mem_gamma X la γ.2, inv_one, one_mul]
    exact horth _ (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.ortho_bOf X hx) γ
  calc ‖_root_.ReciprocityTheory.ChartRestriction.G.AR.Up.poin X la P (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x))‖
      ≤ ∑' γ : X.Γ, ‖(X.χ la γ.1)⁻¹ * P (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)))‖ :=
        norm_tsum_le_tsum_norm (hsumm _ hx'd)
    _ ≤ ∑' γ : X.Γ, max C 0 * Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)))) :=
        Summable.tsum_le_tsum hle (hsumm _ hx'd) (hS.mul_left _)
    _ = max C 0 * ∑' γ : X.Γ, Real.sqrt (κ (_root_.ReciprocityTheory.ChartRestriction.G.FD.lact γ.1 (_root_.ReciprocityTheory.ChartRestriction.G.FD.rmul x (_root_.ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData.bOf X x)))) :=
        tsum_mul_left
    _ ≤ max C 0 * C₁.toReal := mul_le_mul_of_nonneg_left hSle (le_max_right _ _)
end GlobalTheory.PoinHol
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PoincareClosed
theorem unfold_poincare_onto :
    (∀ (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ FF, IsFundSet X x0 FF → ∀ ψ : Frame X.Ψ r → ℝ≥0∞, Measurable ψ → (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, ψ (rmul x b) = ψ x) → ∫⁻ z, ψ (cpt X x0 z) ∂muF X x0 = ∫⁻ z in FF, ∑' γ : X.Γ, ψ (lact γ.1 (cpt X x0 z)) ∂muF X x0) ∧ (KaUnfoldStatement (E := E)) ∧ (PairUnfoldStatement (E := E)) ∧ (PoinStatement (E := E)) ∧ (OntoStatement (E := E)) := by
  obtain ⟨-, hMeas, -, hExt⟩ := GlobalTheory.FrameMeasureClosed.measure_statements (E := E)
  have hUnf := GlobalTheory.Unfold.lintegral_unfold (E := E) hMeas
  have hκ := GlobalTheory.kaFrame (E := E) GlobalTheory.FramePotential.frame_potential_basic
    GlobalTheory.MinorRatioNear.minorRatio_near (GlobalTheory.FrameSumBound.frame_sum_bound GlobalTheory.grpSep)
  have hKa : KaUnfoldStatement (E := E) := GlobalTheory.kaUnfold_of_unfold_of_kappa hUnf hκ
  have hPair : PairUnfoldStatement (E := E) :=
    GlobalTheory.PairUnfold.pairUnfold_of_unfold (GlobalTheory.UnfoldComplex.unfold_integral hUnf) hKa
  have hN := GlobalTheory.NormFactor.nfac_transform (E := E)
  have hPoin : PoinStatement (E := E) :=
    GlobalTheory.PoincareAssembly.poinStatement_of hκ
      (GlobalTheory.PointSup.pointSup hMeas GlobalTheory.OrthNear.orthNear hN)
      (GlobalTheory.norm_le_sqrt_weight_near_orthonormal hMeas GlobalTheory.OrthNear.orthNear hN)
      (GlobalTheory.PoinHol.poin_summable_isBddSec GlobalTheory.differentiableOn_tsum_of_norm_le hN)
      (GlobalTheory.poincare_sqIntegrable_fundSet hUnf)
  exact ⟨hUnf, hKa, hPair, hPoin,
    onto_of hPoin hExt RhGradFStatement_holds exhaustG_holds hKa hPair bigCellStatement_holds
      OmFConnStatement_holds⟩
end GlobalTheory.PoincareClosed
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.Up
section API
variable {r : ℕ} {X : Data E r} (Xa : ArchInM X) (Fl : FlatM X Xa) (n : ℕ) {x : Frame X.Ψ r}
end API
end GlobalTheory.Up
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.Up
section API
variable {r : ℕ} {X : Data E r} (Xa : ArchInM X) (Fl : FlatM X Xa) (n : ℕ) {x : Frame X.Ψ r}
end API
end GlobalTheory.Up
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.Shares.DivOne
open GlobalTheory.Up GlobalTheory.Up.DivUpPf
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
theorem inAt_iffG (Xa : ArchInM X) (Fl : FlatM X Xa) (G : Wt X.Ψ r) (x0 : Frame X.Ψ r) (bb t : ℝ)
    (k0 : Fin (nd X)) (hnull : volume {y | y ∈ OmF X x0 ∧ Fl.s k0 (cpt X x0 y) = 0} = 0)
    (F : V (nd X) → ℂ) :
    InAt X x0 (fun x => open Classical in if x ∈ X.dom then
      ENNReal.ofReal (Real.exp (-phla X G x)) * ENNReal.ofReal (∑ k, ‖Xa.w k x‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
        ENNReal.ofReal (∑ k, ‖Fl.s k x‖ ^ 2) ^ (-t) else 0) bb F ↔
      ∫⁻ z in OmF X x0, ENNReal.ofReal (‖F z‖ ^ 2 *
        (∑ k, ‖Fl.s k (cpt X x0 z)‖ ^ 2) ^ (-t) *
        Real.exp (-smoothWtG Xa G x0 bb z)) < ⊤ := by
  have hU := OntoB.isOpen_OmF X x0
  have hd : AEMeasurable (fun z => ENNReal.ofReal (densF X x0 z)) (volume.restrict (OmF X x0)) :=
    (OntoB.densF_continuousOn.aemeasurable hU.measurableSet).ennreal_ofReal
  unfold InAt muF
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine iff_of_eq (congrArg (· < ⊤) (lintegral_congr_ae ?_))
  have hae : ∀ᵐ z ∂(volume : Measure (V (nd X))), z ∈ OmF X x0 → Fl.s k0 (cpt X x0 z) ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hnull
    simpa using hz
  filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae hae] with z hz hz'
  have hs : ∃ k, Fl.s k (cpt X x0 z) ≠ 0 := ⟨k0, hz' hz⟩
  have hsp : 0 < ∑ k, ‖Fl.s k (cpt X x0 z)‖ ^ 2 := sum_normSq_pos hs
  have hdom : cpt X x0 z ∈ X.dom := hz
  have hw := sum_normSq_w_pos Xa hdom
  have hdp := OntoB.densF_pos hz
  have hka : 0 < kaF X x0 bb z := Real.exp_pos _
  simp only [Pi.mul_apply]
  rw [if_pos hdom, ENNReal.ofReal_rpow_of_pos hw, ENNReal.ofReal_rpow_of_pos hsp,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw.le _)),
    Real.rpow_def_of_pos hw, Real.rpow_def_of_pos hsp, ← Real.exp_add, ← Real.exp_add,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hdp.le]
  congr 1
  rw [kaF, div_eq_mul_inv, ← Real.exp_neg]
  conv_lhs => rw [← Real.exp_log hdp]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  unfold smoothWtG
  ring
end
end GlobalTheory.Shares.DivOne
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.Shares.DivOne
open GlobalTheory.Up GlobalTheory.Up.DivUpPf
theorem divOne_up : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (G : Wt X.Ψ r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ bb : ℝ, (∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, bb * leviRh X x0 z ξ ≤ leviO X x0 (phla X G) z ξ - leviDens X x0 z ξ) → (∃ k0, ∃ z ∈ OmF X x0, Fl.s k0 (cpt X x0 z) ≠ 0) → ∀ F : V (nd X) → ℂ, DifferentiableOn ℂ F (OmF X x0) → InAt X x0 (fun x => open Classical in if x ∈ X.dom then ENNReal.ofReal (Real.exp (-phla X G x)) * ENNReal.ofReal (∑ k, ‖Xa.w k x‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ENNReal.ofReal (∑ k, ‖Fl.s k x‖ ^ 2) ^ (-(((nd X + 1 : ℕ) : ℝ) - 1 / 2)) else 0) bb F → ∃ H : Fin (nd X) → V (nd X) → ℂ, (∀ k, DifferentiableOn ℂ (H k) (OmF X x0) ∧ InAt X x0 (fun x => open Classical in if x ∈ X.dom then ENNReal.ofReal (Real.exp (-phla X G x)) * ENNReal.ofReal (∑ k, ‖Xa.w k x‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ENNReal.ofReal (∑ k, ‖Fl.s k x‖ ^ 2) ^ (-(((nd X : ℕ) : ℝ) - 1 / 2)) else 0) bb (H k)) ∧ ∀ z ∈ OmF X x0, F z = ∑ k, Fl.s k (cpt X x0 z) * H k z := by
  intro E _ _ _ r X Xa Fl G x0 ho bb hm ⟨k0, z0, hz0, hz0'⟩ F hF hI
  have hU := OntoB.isOpen_OmF X x0
  have hc := OmFConnStatement_holds r X x0 ho
  have hgn := HE.hgn_of hU hc (s_diffOn Fl x0 k0) hz0 (fun h => hz0' h.self_of_nhds)
  have hnull := HE.zeros_null hU (s_diffOn Fl x0 k0) hgn
  obtain ⟨S, hS, -⟩ := exhaustG_holds r X x0 ho _ (s_diffOn Fl x0 k0)
  have hcast : ((nd X + 1 : ℕ) : ℝ) - 1 / 2 = ((nd X : ℝ) - 1 / 2) + 1 := by
    push_cast; ring
  rw [inAt_iffG Xa Fl G x0 bb _ k0 hnull, hcast] at hI
  obtain ⟨H, hH, hFH⟩ := SkodaIter.step Xa.n_ge hU (s := fun k z => Fl.s k (cpt X x0 z)) k0
    (s_diffOn Fl x0) hgn ⟨S, hS⟩ (smoothWtG_contDiffOn Xa G x0 bb)
    (fun z hz ξ => smoothWtG_levi Xa G x0 bb hz ξ (hm z hz ξ)) (t := (nd X : ℝ) - 1 / 2)
    (by linarith) hF hI
  exact ⟨H, fun k => ⟨(hH k).1, (inAt_iffG Xa Fl G x0 bb _ k0 hnull _).2 (hH k).2⟩, hFH⟩
end GlobalTheory.Shares.DivOne
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.one_division_upstairs_free_weight : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (G : Wt X.Ψ r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ bb : ℝ, (∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, bb * leviRh X x0 z ξ ≤ leviO X x0 (phla X G) z ξ - leviDens X x0 z ξ) → (∃ k0, ∃ z ∈ OmF X x0, Fl.s k0 (cpt X x0 z) ≠ 0) → ∀ F : V (nd X) → ℂ, DifferentiableOn ℂ F (OmF X x0) → InAt X x0 (fun x => open Classical in if x ∈ X.dom then ENNReal.ofReal (Real.exp (-phla X G x)) * ENNReal.ofReal (∑ k, ‖Xa.w k x‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ENNReal.ofReal (∑ k, ‖Fl.s k x‖ ^ 2) ^ (-(((nd X + 1 : ℕ) : ℝ) - 1 / 2)) else 0) bb F → ∃ H : Fin (nd X) → V (nd X) → ℂ, (∀ k, DifferentiableOn ℂ (H k) (OmF X x0) ∧ InAt X x0 (fun x => open Classical in if x ∈ X.dom then ENNReal.ofReal (Real.exp (-phla X G x)) * ENNReal.ofReal (∑ k, ‖Xa.w k x‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ENNReal.ofReal (∑ k, ‖Fl.s k x‖ ^ 2) ^ (-(((nd X : ℕ) : ℝ) - 1 / 2)) else 0) bb (H k)) ∧ ∀ z ∈ OmF X x0, F z = ∑ k, Fl.s k (cpt X x0 z) * H k z := by
  first | exact @GlobalTheory.Shares.DivOne.divOne_up | exact GlobalTheory.Shares.DivOne.divOne_up | (intros; apply GlobalTheory.Shares.DivOne.divOne_up <;> assumption)
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.DivFreeWeight
open ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra GlobalTheory.Up.DivCorePf
theorem division_order_one : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (G : Wt X.Ψ r), (∃ bb m : ℝ, 4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < bb ∧ bb ^ 2 * ((X.Ψ.card * min X.p0 (r - X.p0) : ℕ) : ℝ) + bb < m ∧ ∀ x0, IsOrth X x0 → ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, m * leviRh X x0 z ξ ≤ leviO X x0 (phla X G) z ξ - leviDens X x0 z ξ) → (∀ P, X.IsBddSec (G + (nd X + 1) • Xa.L) P → P ∈ X.SS (G + (nd X + 1) • Xa.L)) → (∃ (K : ℕ) (g : Fin K → Frame X.Ψ r → ℂ), ∀ f ∈ X.SS (G + (nd X + 1) • Xa.L), ∃ c : Fin K → ℂ, ∀ x ∈ X.dom, f x = ∑ i, c i * g i x) → ∀ f, X.IsBddSec (G + (nd X + 1) • Xa.L) f → (∃ C : ℝ, ∀ x ∈ X.dom, X.pnorm (G + (nd X + 1) • Xa.L) f x ^ 2 ≤ C * (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) ^ (nd X + 1)) → (∀ j, f (Fl.xs j) = 0) → ∃ h : Fin (nd X) → Frame X.Ψ r → ℂ, (∀ k, X.IsBddSec (G + nd X • Xa.L) (h k)) ∧ ∀ x ∈ X.dom, f x = ∑ k, Fl.s k x * h k x := by
  intro E _ _ _ r X Xa Fl G ⟨bb, m, hbb, hbm, hmar⟩ hcusp ⟨K, gs, hgs⟩ f hf hfC hvan
  have h2 := Xa.n_ge
  have hPD : PropDisc X := GlobalTheory.ClosedDiscontinuity.propDisc_closed r X
  obtain ⟨-, -, -, hPo, hOn⟩ := GlobalTheory.PoincareClosed.unfold_poincare_onto (E := E)
  have hExt := GlobalTheory.FrameMeasureClosed.extF_holds (E := E)
  obtain ⟨x0, ho⟩ : ∃ x0, IsOrth X x0 := by
    choose P hP hG using X.signature
    exact ⟨fun τ => P τ, fun τ => hG τ⟩
  obtain ⟨FF, hFF⟩ := fundSet_holds r X x0 ho hPD
  have hbb0 : 0 ≤ bb := le_trans (by positivity) hbb.le
  have hbm' : bb ≤ m := by
    have : 0 ≤ bb ^ 2 * ((X.Ψ.card * min X.p0 (r - X.p0) : ℕ) : ℝ) := by positivity
    linarith
  have hs : ∀ k, X.IsSec Xa.L (Fl.s k) := fun k => (Fl.s_van k).1.1.1
  have hIn := GlobalTheory.T.square_integrable_singular_metric_order_one E r X Xa Fl G x0 ho FF hFF f hf.1 hfC hvan
  obtain ⟨hMT, hLT, hET⟩ := GlobalTheory.T.singularMetricFreeDivisor_invariant_lower_bound E r X Xa Fl G (nd X + 1) (by omega)
  obtain ⟨hMn, hLn, -⟩ := GlobalTheory.T.singularMetricFreeDivisor_invariant_lower_bound E r X Xa Fl G (nd X) (by omega)
  obtain ⟨⟨k0, z0, hz0, hz0'⟩, hLev⟩ := GlobalTheory.T.singularMetricFreeDivisor_smooth_curvature E r X Xa Fl G (nd X + 1) (by omega) x0 ho
  obtain ⟨F, P, hF, hFI, hP, hPF, hpo⟩ := hOn r X x0 ho hPD _ _
    (fun x => phla X G x + (1 / 2) * Real.log (∑ k, ‖Xa.w k x‖ ^ 2) +
      (((nd X + 1 : ℕ) : ℝ) - 1 / 2) * Real.log (∑ k, ‖Fl.s k x‖ ^ 2))
    (fun z => Fl.s k0 (cpt X x0 z)) bb m hMT hLT hbb hbm (OntoB.hol_comp X x0 (hs k0).1)
    ⟨z0, hz0, hz0'⟩ (hLev k0).1 (fun z hz hz' => hET _ hz ⟨k0, hz'⟩)
    (fun z hz hz' ξ => (hmar x0 ho z hz ξ).trans ((hLev k0).2 z hz hz' ξ)) hcusp FF hFF
    ⟨K, gs, fun f hf _ => hgs f hf⟩ _ (hcusp _ hf) hIn
  obtain ⟨H, hH, hFH⟩ := GlobalTheory.T.one_division_upstairs_free_weight E r X Xa Fl G x0 ho bb
    (fun z hz ξ => (mul_le_mul_of_nonneg_right hbm'
      (OntoB.levi_rh_nonneg RhGradFStatement_holds ho hz ξ)).trans (hmar x0 ho z hz ξ))
    ⟨k0, z0, hz0, hz0'⟩ F hF hFI
  choose Q hQ hQH using fun k => exists_extension hExt ho hLn hbb0 (hH k).1 (hH k).2
  have hPQ := fun k => hPo r X x0 ho hPD _ _ bb hMn hLn hbb (H k) (Q k) (hH k).1 (hH k).2 (hQ k) (hQH k)
  have hwt : G + (nd X + 1) • Xa.L = G + nd X • Xa.L + Xa.L := by
    rw [succ_nsmul, add_assoc]
  have hsum : ∀ y ∈ X.dom, P y = ∑ k, Fl.s k y * Q k y := by
    intro y hy
    refine sub_eq_zero.1 (bigCellStatement_holds r X x0 ho (G + (nd X + 1) • Xa.L)
      (fun y => P y - ∑ k, Fl.s k y * Q k y) ⟨?_, fun x hx b hb => ?_⟩ (fun z hz => ?_) y hy)
    · exact hP.1.sub (DifferentiableOn.fun_sum fun k _ => (hs k).1.mul (hQ k).1)
    · beta_reduce
      rw [mul_sub, hP.2 x hx b hb, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hs k).2.1 x hx b hb, (hQ k).2 x hx b hb, hwt, bchar_add X hb _ Xa.L]
      ring
    · rw [hPF z hz, hFH z hz, sub_eq_zero]
      exact Finset.sum_congr rfl fun k _ => by rw [hQH k z hz]
  refine ⟨fun k => poin X (G + nd X • Xa.L) (Q k), fun k => (hPQ k).2.1, fun x hx => ?_⟩
  rw [← hpo x hx, hwt]
  exact poin_sum_mul _ (fun k _ => hs k) hsum hx fun k _ => (hPQ k).1 x hx
end GlobalTheory.DivFreeWeight
end
section
namespace GlobalTheory.Shares.VanDiv
section Model
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
theorem model_division (Xa : ArchInM X) (Fl : FlatM X Xa) (hm : Margins X Xa) (k : ℕ)
    (hfin : ∃ (K : ℕ) (g : Fin K → Frame X.Ψ r → ℂ), ∀ f ∈ X.SS (Xa.Fp + (k + (nd X + 1)) • Xa.L),
      ∃ c : Fin K → ℂ, ∀ x ∈ X.dom, f x = ∑ i, c i * g i x)
    (g : Frame X.Ψ r → ℂ) (hg : X.IsBddSec (Xa.Fp + k • Xa.L) g) (hv : ∀ j, g (Fl.xs j) = 0) :
    ∃ h : Fin (nd X) → Frame X.Ψ r → ℂ, (∀ i, h i ∈ X.SS (Xa.Fp + (k + nd X) • Xa.L)) ∧
      ∀ x ∈ X.dom, g x * Fl.w0 x ^ (nd X + 1) = ∑ i, Fl.s i x * h i x := by
  obtain ⟨-, ⟨bb, m, hbb, hbm, hmar⟩, hL, -, hcusp⟩ := hm
  have e : ∀ a : ℕ, Xa.Fp + k • Xa.L + a • Xa.L = Xa.Fp + (k + a) • Xa.L := fun a => by
    rw [add_nsmul, add_assoc]
  obtain ⟨C, hC⟩ := hg.2
  have hC2 : ∀ x ∈ X.dom, X.pnorm (Xa.Fp + k • Xa.L) g x ^ 2 ≤ C ^ 2 := fun x hx =>
    pow_le_pow_left₀ (BoundedSectionAlgebra.pnorm_nonneg X _ _ _) (hC x hx) 2
  obtain ⟨B, hB⟩ := Fl.weightForm_vanishes.1.1.2
  obtain ⟨K, hK⟩ := Fl.denom_le_family
  obtain ⟨h, hh, hs⟩ := GlobalTheory.DivFreeWeight.division_order_one E r X Xa Fl (Xa.Fp + k • Xa.L)
    ⟨bb, m, hbb, hbm, fun x0 ho z hz ξ => by
      have h1 := hmar x0 ho z hz ξ
      have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hL x0 ho z hz ξ)
      rw [leviO_phla_add_nsmul x0 _ _ k hz]
      linarith⟩
    (by rw [e]; exact hcusp _) (by rw [e]; exact hfin)
    (fun x => g x * Fl.w0 x ^ (nd X + 1))
    ⟨GlobalTheory.Up.DivCorePf.isSec_mul hg.1 (GlobalTheory.Up.DivCorePf.isSec_pow Fl.weightForm_vanishes.1.1.1 _),
      √(C ^ 2 * (B ^ 2) ^ (nd X + 1)), fun x hx => by
        refine Real.le_sqrt_of_sq_le ?_
        rw [pnorm_mul_pow_sq _ _ _ _ _ hx]
        exact mul_le_mul (hC2 x hx) (pow_le_pow_left₀ (sq_nonneg _)
          (pow_le_pow_left₀ (BoundedSectionAlgebra.pnorm_nonneg X _ _ _) (hB x hx) 2) _) (by positivity) (by positivity)⟩
    ⟨C ^ 2 * |K| ^ (nd X + 1), fun x hx => by
      rw [pnorm_mul_pow_sq _ _ _ _ _ hx, mul_assoc, ← mul_pow]
      refine mul_le_mul (hC2 x hx) (pow_le_pow_left₀ (sq_nonneg _) ((hK x hx).trans ?_) _)
        (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
    (fun j => by simp [hv j])
  exact ⟨h, fun i => hcusp _ _ (e _ ▸ hh i), hs⟩
end Model
end GlobalTheory.Shares.VanDiv
end
section
namespace GlobalTheory.Shares.VanDiv
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
theorem vanishing_division : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ (N : ℕ) (wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (c1 : ℝ) (A : ArchAt h j w wF Tn c1) (t : Idx D j N → ℂ) (Fl : FlatAt h j A t) (δ : ℕ) (xs : Fin δ → R.Y) (en : Fin δ ≃ Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ), (∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩) → (∀ k : ℕ, RdOnto h j (addL wF wL k)) → ∀ k : ℕ, ∀ g ∈ R.sp (addL wF wL k) Set.univ, (∀ q, g (xs q) = 0) → ∃ m : ℕ, R.s w t 0 ^ (m + 1) * g ∈ R.deep w t (addL wF wL (k + m)) 1 := by
  intro D T h j hj n R e hR N wL wF w Tn c1 A t Fl δ xs en hen honto k g hg hv
  classical
  have hwt : ∀ (a : ℕ) c, laR T j (addL wF wL a) c = (A.Xa c).Fp + a • (A.Xa c).L := fun a c => by
    rw [(GlobalTheory.Shares.WtDic.weights_dictionary D T h j hj c).2.2.1, A.hF, A.hL]
  obtain ⟨f, hf, hgf⟩ := (GlobalTheory.Shares.span_readings_components D T h j hj n R e hR (addL wF wL k)).1 g hg
  have hfin : ∀ (a : ℕ) (c : (T.U j T.σ₀).Comp), ∃ (K : ℕ) (b : Fin K → Frame ((T.U j T.σ₀).X c).Ψ D.R.r → ℂ),
      ∀ f ∈ ((T.U j T.σ₀).X c).SS ((A.Xa c).Fp + a • (A.Xa c).L),
      ∃ cc : Fin K → ℂ, ∀ x ∈ ((T.U j T.σ₀).X c).dom, f x = ∑ i, cc i * b i x := by
    intro a c
    obtain ⟨K, b, hb⟩ := sp_le_span R (addL wF wL a)
    refine ⟨K, fun i => rdR h j (b i) c, fun p hp => ?_⟩
    have h1 := (GlobalTheory.Shares.span_readings_components D T h j hj n R e hR _).2.1 _ _ (honto a)
      (Function.update (fun _ => 0) c p) (fun c' => by
        by_cases hc : c' = c
        · subst hc
          rw [Function.update_self, hwt]
          exact hp
        · rw [Function.update_of_ne hc]
          exact (siegelSpaceAlgebra_holds _ _ _ 0 0).2.2.1.1.1)
    obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hb h1)
    refine ⟨cc, fun x hx => ?_⟩
    have h2 := congrFun hcc (e.symm ⟨c, ⟨x, hx⟩⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hR.2] at h2
    rw [Equiv.apply_symm_apply] at h2
    simpa using h2.symm
  have hdiv := fun c => model_division (A.Xa c) (Fl.Fl c) (A.mar c) k (hfin _ c) (f c)
    (hwt k c ▸ (hf c).1.1) (fun i => by
      have h1 := hv (en.symm ⟨c, i⟩)
      rw [hgf, hen, Equiv.apply_symm_apply] at h1
      exact h1)
  choose H hH hsum using hdiv
  refine ⟨WeightFamilies.dimY D j, ?_⟩
  have hs : ∀ i y, R.s w t i y = ∑ a, t (i, a) * rdR h j (w a) (e y).1 (e y).2.1 := fun i y => by
    simp only [Rdg.s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hR.2]
  have hmem : ∀ i : Fin (WeightFamilies.dimY D j),
      (fun y => H (e y).1 (Fin.cast (A.dim _).symm i) (e y).2.1) ∈ R.sp (addL wF wL (k + WeightFamilies.dimY D j)) Set.univ :=
    fun i => (GlobalTheory.Shares.span_readings_components D T h j hj n R e hR _).2.1 _ _ (honto _) (fun c => H c (Fin.cast (A.dim c).symm i))
      (fun c => by
        rw [hwt]
        have h1 := hH c (Fin.cast (A.dim c).symm i)
        rwa [show k + nd ((T.U j T.σ₀).X c) = k + WeightFamilies.dimY D j by rw [A.dim c]] at h1)
  have heq : R.s w t 0 ^ (WeightFamilies.dimY D j + 1) * g =
      ∑ i : Fin (WeightFamilies.dimY D j), R.mon w t (Pi.single i 1) * fun y => H (e y).1 (Fin.cast (A.dim _).symm i) (e y).2.1 := by
    have hmon : ∀ i : Fin (WeightFamilies.dimY D j), R.mon w t (Pi.single i 1) = R.s w t i.succ := fun i => by
      unfold Rdg.mon
      rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
      simp
    funext y
    simp only [hmon, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, hs]
    have h1 := hsum _ _ (e y).2.2
    rw [show nd ((T.U j T.σ₀).X (e y).1) + 1 = WeightFamilies.dimY D j + 1 by rw [A.dim]] at h1
    rw [← Fl.h0, hgf, mul_comm, h1]
    refine Fintype.sum_equiv (finCongr (A.dim (e y).1)) _ _ fun a => ?_
    rw [Fl.hs]
    rfl
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨Pi.single i 1, _, by simp, hmem i, rfl⟩
end GlobalTheory.Shares.VanDiv
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.cuspForm_vanishing_at_points_mul_pow_mem_span : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ (N : ℕ) (wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (c1 : ℝ) (A : ArchAt h j w wF Tn c1) (t : Idx D j N → ℂ) (Fl : FlatAt h j A t) (δ : ℕ) (xs : Fin δ → R.Y) (en : Fin δ ≃ Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ), (∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩) → (∀ k : ℕ, RdOnto h j (addL wF wL k)) → ∀ k : ℕ, ∀ g ∈ R.sp (addL wF wL k) Set.univ, (∀ q, g (xs q) = 0) → ∃ m : ℕ, R.s w t 0 ^ (m + 1) * g ∈ R.deep w t (addL wF wL (k + m)) 1 := by
  first | exact @GlobalTheory.Shares.VanDiv.vanishing_division | exact GlobalTheory.Shares.VanDiv.vanishing_division | (intros; apply GlobalTheory.Shares.VanDiv.vanishing_division <;> assumption)
end
section
noncomputable section
namespace GlobalTheory.Containment
section Model
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
  MeasureTheory Topology GlobalTheory.Shares ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem division_one' (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (hm : Margins X Xa) {D Tn : ℕ}
    (hD : nd X = D) (hT : Xa.T = Tn)
    (hfin : ∃ (K : ℕ) (g : Fin K → Frame X.Ψ r → ℂ), ∀ f ∈ X.SS (Xa.Fp + Tn • Xa.L),
      ∃ c : Fin K → ℂ, ∀ x ∈ X.dom, f x = ∑ i, c i * g i x)
    {m : ℕ} (t : Fin m → Frame X.Ψ r → ℂ) (ht : ∀ k, X.IsBddSec Xa.Fp (t k))
    (hs : ∀ v : Fin Fl.δ → ℂ, ∃ a : Fin m → ℂ, ∀ j, ∑ k, a k * t k (Fl.xs j) = v j)
    (f : Frame X.Ψ r → ℂ) (hf : f ∈ X.SSgt (Xa.Fp + Tn • Xa.L) Xa.c1)
    (cc : (Fin D → ℕ) → Fin m → ℂ)
    (hO : ∀ j, (fun z : V (nd X) => f (cpt X (Fl.xs j) z) - ∑ α ∈ multiLt D (Tn - D), ∑ k,
      cc α k * (∏ q, Fl.s (Fin.cast hD.symm q) (cpt X (Fl.xs j) z) ^ α q) *
        Fl.w0 (cpt X (Fl.xs j) z) ^ (Tn - ∑ q, α q) * t k (cpt X (Fl.xs j) z))
        =O[𝓝 0] fun z => ‖z‖ ^ (Tn - D)) :
    ∃ h : (Fin D → ℕ) → Frame X.Ψ r → ℂ,
      (∀ α ∈ Finset.Nat.antidiagonalTuple D (Tn - D), h α ∈ X.SS (Xa.Fp + D • Xa.L)) ∧
      ∀ x ∈ X.dom, f x - ∑ α ∈ multiLt D (Tn - D), ∑ k,
        cc α k * (∏ q, Fl.s (Fin.cast hD.symm q) x ^ α q) * Fl.w0 x ^ (Tn - ∑ q, α q) * t k x =
        ∑ α ∈ Finset.Nat.antidiagonalTuple D (Tn - D), (∏ q, Fl.s (Fin.cast hD.symm q) x ^ α q) * h α x := by
  subst hD hT
  exact division_one X Xa Fl hm hfin t ht hs f hf cc hO
end Model
end GlobalTheory.Containment
end
end
section
noncomputable section
namespace GlobalTheory.Containment
section Model
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
  MeasureTheory Topology GlobalTheory.Shares ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem division_all {κ : Type} (X : κ → Data E r) (Xa : ∀ k, ArchInM (X k)) (Fl : ∀ k, FlatM (X k) (Xa k))
    (hm : ∀ k, Margins (X k) (Xa k)) {D Tn : ℕ} (hD : ∀ k, nd (X k) = D) (hT : ∀ k, (Xa k).T = Tn)
    (hfin : ∀ k, ∃ (K : ℕ) (g : Fin K → Frame (X k).Ψ r → ℂ), ∀ f ∈ (X k).SS ((Xa k).Fp + Tn • (Xa k).L),
      ∃ c : Fin K → ℂ, ∀ x ∈ (X k).dom, f x = ∑ i, c i * g i x)
    {m : ℕ} (t : Fin m → ∀ k, Frame (X k).Ψ r → ℂ) (ht : ∀ i k, (X k).IsBddSec (Xa k).Fp (t i k))
    (hs : ∀ v : (Σ k, Fin (Fl k).δ) → ℂ, ∃ a : Fin m → ℂ, ∀ p, ∑ i, a i * t i p.1 ((Fl p.1).xs p.2) = v p)
    (f : ∀ k, Frame (X k).Ψ r → ℂ) (hf : ∀ k, f k ∈ (X k).SSgt ((Xa k).Fp + Tn • (Xa k).L) (Xa k).c1) :
    ∃ (cc : (Fin D → ℕ) → Fin m → ℂ) (h : ∀ k, (Fin D → ℕ) → Frame (X k).Ψ r → ℂ),
      (∀ k, ∀ α ∈ Finset.Nat.antidiagonalTuple D (Tn - D), h k α ∈ (X k).SS ((Xa k).Fp + D • (Xa k).L)) ∧
      ∀ k, ∀ x ∈ (X k).dom, f k x - ∑ α ∈ multiLt D (Tn - D), ∑ i,
        cc α i * (∏ q, (Fl k).s (Fin.cast (hD k).symm q) x ^ α q) * (Fl k).w0 x ^ (Tn - ∑ q, α q) * t i k x =
        ∑ α ∈ Finset.Nat.antidiagonalTuple D (Tn - D),
          (∏ q, (Fl k).s (Fin.cast (hD k).symm q) x ^ α q) * h k α x := by
  classical
  have hs0 : ∀ k j a, (Fl k).s a ((Fl k).xs j) = 0 := fun k j =>
    ((Fl k).S_eq _ ((Fl k).xs_mem j)).2 ⟨j, 1, one_mem _, nmat (X k) 0, GlobalTheory.LeadJets.nmat_zero_mem_Bor _, by
      rw [GlobalTheory.LeadJets.rmul_nmat_zero, GlobalTheory.LeadJets.lact_one]⟩
  obtain ⟨cc, hcc⟩ := GlobalTheory.JetsPure.main (Σ k, Fin (Fl k).δ) (Fin m) D Tn (Tn - D) (by omega)
    (fun p => nd (X p.1)) (fun p => finCongr (hD p.1))
    (fun p z => f p.1 (cpt (X p.1) ((Fl p.1).xs p.2) z))
    (fun p z => (Fl p.1).w0 (cpt (X p.1) ((Fl p.1).xs p.2) z))
    (fun p q z => (Fl p.1).s (Fin.cast (hD p.1).symm q) (cpt (X p.1) ((Fl p.1).xs p.2) z))
    (fun p i z => t i p.1 (cpt (X p.1) ((Fl p.1).xs p.2) z))
    (fun p => by
      have hx := (Fl p.1).xs_mem p.2
      refine (eventually_diff _ hx (hf p.1).1.1.1.1).and ((eventually_diff _ hx (Fl p.1).weightForm_vanishes.1.1.1.1).and
        (Filter.Eventually.and ?_ ?_))
      · exact Filter.eventually_all.2 fun q => eventually_diff _ hx ((Fl p.1).s_van _).1.1.1.1
      · exact Filter.eventually_all.2 fun i => eventually_diff _ hx (ht i p.1).1.1)
    (fun p => ⟨by simpa only [GlobalTheory.LeadJets.cpt_zero] using (Fl p.1).w0_ne p.2,
      fun q => by simpa only [GlobalTheory.LeadJets.cpt_zero] using hs0 p.1 p.2 _, (Fl p.1).coord p.2⟩)
    (by simpa only [GlobalTheory.LeadJets.cpt_zero] using hs)
  have hsk : ∀ k, ∀ v : Fin (Fl k).δ → ℂ, ∃ a : Fin m → ℂ, ∀ j, ∑ i, a i * t i k ((Fl k).xs j) = v j := by
    intro k v
    obtain ⟨a, ha⟩ := hs fun p => if hp : p.1 = k then v (Fin.cast (by rw [hp]) p.2) else 0
    exact ⟨a, fun j => by simpa using ha ⟨k, j⟩⟩
  choose h hh hx using fun k => division_one' (X k) (Xa k) (Fl k) (hm k) (hD k) (hT k) (hfin k)
    (fun i => t i k) (fun i => ht i k) (hsk k) (f k) (hf k) cc fun j => hcc ⟨k, j⟩
  exact ⟨cc, h, hh, hx⟩
end Model
end GlobalTheory.Containment
end
end
section
noncomputable section
namespace GlobalTheory.Containment
section Record
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
theorem main : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ (N : ℕ) (wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (c1 : ℝ) (A : ArchAt h j w wF Tn c1) (t : Idx D j N → ℂ) (Fl : FlatAt h j A t) (δ : ℕ) (xs : Fin δ → R.Y) (en : Fin δ ≃ Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ), (∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩) → (∀ k : ℕ, RdOnto h j (addL wF wL k)) → ∀ (CR c : ℝ), c1 = WeightFamilies.c1 D CR Tn c j → (∀ F ∈ WeightFamilies.MggK (recB h.toLawsCore) CR Tn c j (addL wF wL Tn), ∀ k : (T.U j T.σ₀).Comp, rdR h j F k ∈ ((T.U j T.σ₀).X k).SSgt (laR T j (addL wF wL Tn) k) c1) → ∀ (m : ℕ) (θ : Fin m → R.Y → ℂ), (∀ i, θ i ∈ R.sp wF Set.univ) → Submodule.span ℂ (Set.range (vals xs θ)) = ⊤ → R.sp (addL wF wL Tn) (WeightFamilies.MggK n.base CR Tn c j (addL wF wL Tn)) ≤ Submodule.span ℂ (Set.range (R.lead w t Tn (a0 D j Tn) θ)) ⊔ R.deep w t ((recPlusN h j hj n).wF0 wL wF) (a0 D j Tn) := by
  classical
  intro D T h j hj n R e hR N wL wF w Tn c1 A t Fl δ xs en hxs hOnto CR c _ hMg m θ hθ hspan
  have hsp := span_readings_components D T h j hj n R e hR
  have hwt : ∀ (k : (T.U j T.σ₀).Comp) (a : ℕ), laR T j (addL wF wL a) k = (A.Xa k).Fp + a • (A.Xa k).L := fun k a => by
    rw [A.hF, A.hL]
    exact (WtDic.weights_dictionary D T h j hj k).2.2.1 wF wL a
  choose θf hθf hθe using fun i => (hsp wF).1 (θ i) (hθ i)
  have hs : ∀ (i : Fin (WeightFamilies.dimY D j + 1)) (y : R.Y),
      R.s w t i y = ∑ k, t (i, k) * rdR h j (w k) (e y).1 (e y).2.1 := fun i y => by
    unfold Rdg.s
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, hR.2]
  have hs0 : ∀ y, R.s w t 0 y = (Fl.Fl (e y).1).w0 (e y).2.1 := fun y => by rw [hs, Fl.h0]
  have hs1 : ∀ (q : Fin (WeightFamilies.dimY D j)) y,
      R.s w t q.succ y = (Fl.Fl (e y).1).s (Fin.cast (A.dim _).symm q) (e y).2.1 := fun q y => by
    rw [hs, Fl.hs]; rfl
  have hfin : ∀ k : (T.U j T.σ₀).Comp, ∃ (K : ℕ) (g : Fin K → Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ),
      ∀ f ∈ ((T.U j T.σ₀).X k).SS ((A.Xa k).Fp + Tn • (A.Xa k).L),
        ∃ c : Fin K → ℂ, ∀ x ∈ ((T.U j T.σ₀).X k).dom, f x = ∑ i, c i * g i x := by
    intro k
    obtain ⟨K, g, hg⟩ := sp_le_span_fin R (addL wF wL Tn)
    refine ⟨K, fun i x => if hx : x ∈ ((T.U j T.σ₀).X k).dom then g i (e.symm ⟨k, x, hx⟩) else 0, fun f hf => ?_⟩
    have hmem := (hsp (addL wF wL Tn)).2.1 _ _ (hOnto Tn) (Pi.single k f) fun k' => by
      by_cases hk : k' = k
      · subst hk
        rw [Pi.single_eq_same, hwt]; exact hf
      · rw [Pi.single_eq_of_ne hk, hwt]
        exact (A.mar k').2.2.2.2 _ _ (BoundedSectionAlgebra.bdd_zero _ _)
    obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hg hmem)
    refine ⟨cf, fun x hx => ?_⟩
    have h1 := congrFun hcf (e.symm ⟨k, x, hx⟩)
    rw [Equiv.apply_symm_apply, Finset.sum_apply] at h1
    simp only [dif_pos hx]
    simpa using h1.symm
  have hsurj : ∀ v : (Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ) → ℂ, ∃ a : Fin m → ℂ, ∀ p,
      ∑ i, a i * θf i p.1 ((Fl.Fl p.1).xs p.2) = v p := by
    intro v
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (hspan ▸ Submodule.mem_top : (fun q => v (en q)) ∈ Submodule.span ℂ (Set.range (vals xs θ)))
    refine ⟨a, fun p => ?_⟩
    obtain ⟨q, rfl⟩ := en.surjective p
    rw [← congrFun ha q, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = a i * θ i (xs q)
    rw [hθe, hxs]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨cc, g, hg, hx⟩ := division_all (T.U j T.σ₀).X A.Xa Fl.Fl A.mar A.dim A.hT hfin θf
    (fun i k => by rw [A.hF]; exact (hθf i k).1.1) hsurj (rdR h j F)
    (fun k => by rw [← hwt, A.hc]; exact hMg F hF k)
  have hdec : R.ev ((recPlusN h j hj n).inc (addL wF wL Tn) F) =
      ∑ α ∈ ReciprocityTheory.ChartRestriction.G.AR.multiLt (WeightFamilies.dimY D j) (Tn - WeightFamilies.dimY D j), ∑ i,
        cc α i • (R.mon w t α * R.s w t 0 ^ (Tn - ∑ q, α q) * θ i) +
      ∑ α ∈ Finset.Nat.antidiagonalTuple (WeightFamilies.dimY D j) (Tn - WeightFamilies.dimY D j),
        R.mon w t α * fun y => g (e y).1 α (e y).2.1 := by
    funext y
    rw [hR.2, sub_eq_iff_eq_add'.1 (hx (e y).1 (e y).2.1 (e y).2.2)]
    simp only [Rdg.mon, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Finset.prod_apply,
      Pi.pow_apply, smul_eq_mul, hs0, hs1, hθe, mul_assoc]
  show R.ev ((recPlusN h j hj n).inc (addL wF wL Tn) F) ∈ _
  rw [hdec]
  refine Submodule.add_mem_sup (Submodule.sum_mem _ fun α hα => Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨α, GlobalTheory.LeadJets.mem_multiLt.1 hα⟩, i), rfl⟩))
    (Submodule.sum_mem _ fun α hα => Submodule.subset_span
      ⟨α, _, Finset.Nat.mem_antidiagonalTuple.1 hα, ?_, rfl⟩)
  exact (hsp (addL wF wL (WeightFamilies.dimY D j))).2.1 _ _ (hOnto _) (fun k => g k α) fun k => by
    rw [hwt]; exact hg k α hα
end Record
end GlobalTheory.Containment
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.cuspForm_vanishing_low_coeff_mem_leading_add_deep_span : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ (N : ℕ) (wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (c1 : ℝ) (A : ArchAt h j w wF Tn c1) (t : Idx D j N → ℂ) (Fl : FlatAt h j A t) (δ : ℕ) (xs : Fin δ → R.Y) (en : Fin δ ≃ Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ), (∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩) → (∀ k : ℕ, RdOnto h j (addL wF wL k)) → ∀ (CR c : ℝ), c1 = WeightFamilies.c1 D CR Tn c j → (∀ F ∈ WeightFamilies.MggK (recB h.toLawsCore) CR Tn c j (addL wF wL Tn), ∀ k : (T.U j T.σ₀).Comp, rdR h j F k ∈ ((T.U j T.σ₀).X k).SSgt (laR T j (addL wF wL Tn) k) c1) → ∀ (m : ℕ) (θ : Fin m → R.Y → ℂ), (∀ i, θ i ∈ R.sp wF Set.univ) → Submodule.span ℂ (Set.range (vals xs θ)) = ⊤ → R.sp (addL wF wL Tn) (WeightFamilies.MggK n.base CR Tn c j (addL wF wL Tn)) ≤ Submodule.span ℂ (Set.range (R.lead w t Tn (a0 D j Tn) θ)) ⊔ R.deep w t ((recPlusN h j hj n).wF0 wL wF) (a0 D j Tn) := by
  first | exact @GlobalTheory.Containment.main | exact GlobalTheory.Containment.main | (intros; apply GlobalTheory.Containment.main <;> assumption)
end
section
noncomputable section
namespace Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
section Rec
variable {K : Type} [Field K] [NumberField K] (eO : 𝓞 K ≃+* D.what₂.O)
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra (𝓞 K) (R j)]
  [∀ j, IsScalarTower (𝓞 K) K (R j)] (C : ∀ j, WeightFamilies.Wt D j → Submodule K (R j))
omit [NumberField K] [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)]
end Rec
end Formalism.L2.Pj
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.Shares
set_option synthInstance.maxHeartbeats 200000
theorem exists_isRdgU : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)), ∃ (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e := by
  intro D T h j hj n
  have hT := h.unTest j hj T.σ₀ T.good_σ₀
  have hU : IsUnf (T.U j T.σ₀) := h.unf j hj T.σ₀ T.good_σ₀
  let ev : AddMonoidAlgebra (T.R j) (Deg D j) →+* (DomPt T j → ℂ) :=
    (rulEv (T.U j T.σ₀) hT).comp (sumParts (T.R j) (Deg D j))
  have hev : ∀ (u : WeightFamilies.Wt D j) (F : (recB h.toLawsCore).Cusp j u) (y : DomPt T j),
      ev (incG deg (cutR T.C j) u F) y = rdR h j F y.1 y.2.1 := by
    intro u F y
    show rulEv (T.U j T.σ₀) hT (sumParts (T.R j) (Deg D j) (AddMonoidAlgebra.single (deg u) F.1)) y = _
    rw [sumParts_single]
    rfl
  have hsm : ∀ (a : T.Q.c.F) (F : AddMonoidAlgebra (T.R j) (Deg D j)), ev (a • F) = T.σ₀ a • ev F := by
    intro a F
    funext y
    show rdU (T.U j T.σ₀) (sumParts (T.R j) (Deg D j) (a • F)) y.1 y.2.1 =
      T.σ₀ a • rdU (T.U j T.σ₀) (sumParts (T.R j) (Deg D j) F) y.1 y.2.1
    rw [sumParts_smul, map_smulₛₗ]
    rfl
  have hind : ∀ (u : WeightFamilies.Wt D j) (m : ℕ) (F : Fin m → cutR T.C j u),
      LinearIndependent T.Q.c.F F → LinearIndependent ℂ fun i => ev (incG deg (cutR T.C j) u (F i)) := by
    intro u m F hF
    have hb := hF.map' (cutR T.C j u).subtype (Submodule.ker_subtype _)
    have hs : ∀ i, (F i).1 ∈ sec (T.Q.Xo j) T.Q.c (wtA u) u.n := fun i =>
      cusp_le_sec (T.Q.Xo j) T.Q.c (T.U j) (wtA u) u.n (cutR_le T.C j u (F i).2)
    have hli : LinearIndependent ℂ (fun i => rdU (T.U j T.σ₀) (F i).1) :=
      (GlobalTheory.reading_linearIndependent_and_injective GlobalTheory.abelianSchemeLaws_all.1.secBaseChange _ _ _ _ _ _ T.σ₀ _ (Formalism.L2.PjFree.Unf.ofPj (T.U j T.σ₀))
        ((Formalism.L2.PjFree.isUnf_ofPj _).2 hU) (wtA u) u.n).1 m (fun i => (F i).1) hs hb
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    refine hli g ?_
    funext k x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hx : x ∈ ((T.U j T.σ₀).X k).dom
    · have h1 := congrFun hg ⟨k, ⟨x, hx⟩⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun z => g i * z) (hev u (F i) ⟨k, ⟨x, hx⟩⟩).symm
    · refine Finset.sum_eq_zero fun i _ => ?_
      have : rdU (T.U j T.σ₀) (F i).1 k x = 0 := dif_neg hx
      rw [this, mul_zero]
  exact ⟨⟨DomPt T j, T.σ₀, ev, hsm, hind⟩, Equiv.refl _, fun _ => rfl, hev⟩
end GlobalTheory.Shares
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_base_embedding_reading_forms : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)), ∃ (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e := by
  first | exact @GlobalTheory.Shares.exists_isRdgU | exact GlobalTheory.Shares.exists_isRdgU | (intros; apply GlobalTheory.Shares.exists_isRdgU <;> assumption)
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.L2DbarEstimates Topology Filter Asymptotics
namespace GlobalTheory.Shares.LeadDeep
private theorem coeff_lemma_3 {D : ℕ} (M : Finset (Fin D → ℕ)) (A : (Fin D → ℕ) → ℂ)
    (h : ∀ y : Fin D → ℂ, ∑ α ∈ M, A α * ∏ q, y q ^ α q = 0) : ∀ α ∈ M, A α = 0 := by
  classical
  let p : MvPolynomial (Fin D) ℂ :=
    ∑ α ∈ M, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (A α)
  have hp : p = 0 := by
    apply MvPolynomial.funext
    intro y
    simp only [p, map_sum, MvPolynomial.eval_monomial, map_zero]
    rw [← h y]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp
  intro α hα
  have h1 := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α)) hp
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at h1
  rw [Finset.sum_eq_single α] at h1
  · simpa using h1
  · intro β _ hβα
    rw [if_neg]
    intro h'
    exact hβα (Finsupp.equivFunOnFinite.symm.injective h')
  · intro h'
    exact absurd hα h'
end GlobalTheory.Shares.LeadDeep
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.L2DbarEstimates Topology Filter Asymptotics
namespace GlobalTheory.Shares.LeadDeep
private theorem isBigO_norm_pow_of_mem_span_monomial_mul {Y : Type} {D : ℕ} (a : ℕ) (x : Y) (s : Fin D → Y → ℂ) (H : Set (Y → ℂ))
    (φ : V D → Y) (U : Set (V D)) (hU : IsOpen U) (h0U : (0 : V D) ∈ U) (hφ0 : φ 0 = x)
    (hs : ∀ k, DifferentiableOn ℂ (fun z => s k (φ z)) U)
    (hH : ∀ f ∈ H, DifferentiableOn ℂ (fun z => f (φ z)) U) (hs0 : ∀ k, s k x = 0) (g : Y → ℂ)
    (hg : g ∈ Submodule.span ℂ
      {g | ∃ (α : Fin D → ℕ) (f : Y → ℂ), ∑ i, α i = a ∧ f ∈ H ∧ g = (∏ i, s i ^ α i) * f}) :
    (fun z => g (φ z)) =O[𝓝 0] fun z : V D => ‖z‖ ^ a := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α, f, hα, hf, rfl⟩ := hg
    have h1 := GlobalTheory.JetsPure.monomial_isBigO (fun k z => s k (φ z))
      (fun k => (hs k).differentiableAt (hU.mem_nhds h0U)) (fun k => by simp only [hφ0, hs0]) α
    have h2 : (fun z => f (φ z)) =O[𝓝 (0 : V D)] (fun _ => (1 : ℝ)) :=
      Filter.Tendsto.isBigO_one ℝ (((hH f hf).differentiableAt (hU.mem_nhds h0U)).continuousAt)
    have h3 := h1.mul h2
    rw [hα] at h3
    simpa [Finset.prod_apply] using h3
  | zero => simpa using Asymptotics.isBigO_zero (fun z : V D => ‖z‖ ^ a) (𝓝 (0 : V D))
  | add x y _ _ hx hy => simpa using hx.add hy
  | smul r x _ hx => simpa using hx.const_mul_left r
end GlobalTheory.Shares.LeadDeep
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.L2DbarEstimates Topology Filter Asymptotics
namespace GlobalTheory.Shares.LeadDeep
private theorem gs_id_linComb_eq_trF_mul_sval {Y : Type} {D m : ℕ} (T a d : ℕ) (x : Y) (s : Fin D → Y → ℂ) (w0 : Y → ℂ)
    (θ : Fin m → Y → ℂ) (H : Set (Y → ℂ)) (φ : V D → Y) (U : Set (V D)) (hU : IsOpen U)
    (h0U : (0 : V D) ∈ U) (hφ0 : φ 0 = x)
    (hs : ∀ k, DifferentiableOn ℂ (fun z => s k (φ z)) U)
    (hw : DifferentiableOn ℂ (fun z => w0 (φ z)) U)
    (hθ : ∀ i, DifferentiableOn ℂ (fun z => θ i (φ z)) U)
    (hH : ∀ f ∈ H, DifferentiableOn ℂ (fun z => f (φ z)) U) (hs0 : ∀ k, s k x = 0) (hw0 : w0 x ≠ 0)
    (hdet : (fderiv ℂ (fun z => (WithLp.toLp 2 fun k => s k (φ z) / w0 (φ z) : V D)) 0).det ≠ 0)
    (c : (Fin D → ℕ) → Fin m → ℂ) (hlow : ∀ α ∈ multiLt D a, ∀ k, c α k ≠ 0 → d ≤ ∑ q, α q)
    (hda : d < a)
    (hmem : (fun y => ∑ α ∈ multiLt D a, ∑ k, c α k * (∏ q, s q y ^ α q) * w0 y ^ (T - ∑ q, α q) * θ k y) ∈
      Submodule.span ℂ {g | ∃ (α : Fin D → ℕ) (f : Y → ℂ), ∑ i, α i = a ∧ f ∈ H ∧ g = (∏ i, s i ^ α i) * f}) :
    ∀ α ∈ multiLt D a, ∑ q, α q = d → ∑ k, c α k * θ k x = 0 := by
  obtain ⟨C, hC⟩ := (isBigO_norm_pow_of_mem_span_monomial_mul a x s H φ U hU h0U hφ0 hs hH hs0 _ hmem).bound
  have hb : ∃ C : ℝ, ∀ᶠ v in 𝓝 (0 : V D), ‖∑ α ∈ multiLt D a, ∑ k,
      c α k * (∏ q, s q (φ v) ^ α q) * w0 (φ v) ^ (T - ∑ q, α q) * θ k (φ v)‖ ≤ C * ‖v - 0‖ ^ a :=
    ⟨C, by filter_upwards [hC] with v hv; simpa only [sub_zero, norm_pow, norm_norm] using hv⟩
  have hL := GlobalTheory.LeadIndep.lowest_degree U hU 0 h0U (fun k z => s k (φ z)) (fun z => w0 (φ z))
    (fun k z => θ k (φ z)) (multiLt D a) T a d c hs hw hθ (fun k => by simp only [hφ0, hs0])
    (by simpa only [hφ0] using hw0) hlow hda hb
  simp only [hφ0] at hL
  have hsurj : Function.Surjective
      (fderiv ℂ (fun z => (WithLp.toLp 2 fun k => s k (φ z) / w0 (φ z) : V D)) 0) := by
    have hu : IsUnit ((fderiv ℂ (fun z => (WithLp.toLp 2 fun k => s k (φ z) / w0 (φ z) : V D)) 0 :
        V D →L[ℂ] V D) : V D →ₗ[ℂ] V D) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact ((Module.End.isUnit_iff _).mp hu).2
  have hpoly : ∀ y : Fin D → ℂ, ∑ α ∈ multiLt D a,
      ((∑ k, c α k * θ k x) * 0 ^ (∑ q, α q - d) * w0 x ^ (∑ q, α q + (T - ∑ q, α q))) *
        ∏ q, y q ^ α q = 0 := by
    intro y
    obtain ⟨h0, hh0⟩ := hsurj (WithLp.toLp 2 y)
    have h1 := hL h0
    rw [hh0] at h1
    simpa only [PiLp.toLp_apply] using h1
  have hA := coeff_lemma_3 _ _ hpoly
  intro α hα hαd
  have h2 := hA α hα
  rw [hαd, Nat.sub_self, pow_zero, mul_one] at h2
  exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hw0)
end GlobalTheory.Shares.LeadDeep
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.L2DbarEstimates Topology Filter Asymptotics
namespace GlobalTheory.Shares.LeadDeep
theorem coeff_eq_zero {Y : Type} {δ D m : ℕ} (T a : ℕ) (xs : Fin δ → Y) (s : Fin D → Y → ℂ) (w0 : Y → ℂ)
    (θ : Fin m → Y → ℂ) (H : Set (Y → ℂ))
    (hch : ∀ q, ∃ (n : ℕ) (hn : n = D) (φ : V n → Y) (U : Set (V n)), IsOpen U ∧ 0 ∈ U ∧ φ 0 = xs q ∧
      (∀ k, DifferentiableOn ℂ (fun z => s k (φ z)) U) ∧ DifferentiableOn ℂ (fun z => w0 (φ z)) U ∧
      (∀ i, DifferentiableOn ℂ (fun z => θ i (φ z)) U) ∧ (∀ f ∈ H, DifferentiableOn ℂ (fun z => f (φ z)) U) ∧
      (∀ k, s k (xs q) = 0) ∧ w0 (xs q) ≠ 0 ∧
      (fderiv ℂ (fun z => (WithLp.toLp 2 fun k => s (Fin.cast hn k) (φ z) / w0 (φ z) : V n)) 0).det ≠ 0)
    (hθ : LinearIndependent ℂ (vals xs θ)) (c : (Fin D → ℕ) → Fin m → ℂ)
    (hmem : (fun y => ∑ α ∈ multiLt D a, ∑ k, c α k * (∏ q, s q y ^ α q) * w0 y ^ (T - ∑ q, α q) * θ k y) ∈
      Submodule.span ℂ {g | ∃ (α : Fin D → ℕ) (f : Y → ℂ), ∑ i, α i = a ∧ f ∈ H ∧ g = (∏ i, s i ^ α i) * f}) :
    ∀ α ∈ multiLt D a, ∀ k, c α k = 0 := by
  classical
  have key : ∀ d, ∀ α ∈ multiLt D a, ∑ q, α q = d → ∀ k, c α k = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro α hα hαd
      have hda : d < a := by rw [← hαd]; exact GlobalTheory.LeadIndep.mem_multiLt.mp hα
      have hlow : ∀ β ∈ multiLt D a, ∀ k, c β k ≠ 0 → d ≤ ∑ q, β q := by
        intro β hβ k hc
        by_contra hlt
        exact hc (ih _ (not_le.mp hlt) β hβ rfl k)
      have hz : ∀ q, ∑ k, c α k * θ k (xs q) = 0 := by
        intro q
        obtain ⟨n, hn, φ, U, hU, h0U, hφ0, hs, hw, hθ', hH', hs0, hw0, hdet⟩ := hch q
        subst hn
        exact gs_id_linComb_eq_trF_mul_sval T a d (xs q) s w0 θ H φ U hU h0U hφ0 hs hw hθ' hH' hs0 hw0
          (by simpa only [Fin.cast_eq_self] using hdet) c hlow hda hmem α hα hαd
      have hsum : ∑ k, c α k • vals xs θ k = 0 := by
        funext q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vals, Pi.zero_apply]
        exact hz q
      exact Fintype.linearIndependent_iff.mp hθ (c α) hsum
  intro α hα k
  exact key _ α hα rfl k
end GlobalTheory.Shares.LeadDeep
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.L2DbarEstimates Topology Filter Asymptotics
namespace GlobalTheory.Shares.LeadDeep
theorem indep_disjoint {Y : Type} {δ D m : ℕ} (T a : ℕ) (xs : Fin δ → Y) (s : Fin D → Y → ℂ) (w0 : Y → ℂ)
    (θ : Fin m → Y → ℂ) (H : Set (Y → ℂ))
    (hch : ∀ q, ∃ (n : ℕ) (hn : n = D) (φ : V n → Y) (U : Set (V n)), IsOpen U ∧ 0 ∈ U ∧ φ 0 = xs q ∧
      (∀ k, DifferentiableOn ℂ (fun z => s k (φ z)) U) ∧ DifferentiableOn ℂ (fun z => w0 (φ z)) U ∧
      (∀ i, DifferentiableOn ℂ (fun z => θ i (φ z)) U) ∧ (∀ f ∈ H, DifferentiableOn ℂ (fun z => f (φ z)) U) ∧
      (∀ k, s k (xs q) = 0) ∧ w0 (xs q) ≠ 0 ∧
      (fderiv ℂ (fun z => (WithLp.toLp 2 fun k => s (Fin.cast hn k) (φ z) / w0 (φ z) : V n)) 0).det ≠ 0)
    (hθ : LinearIndependent ℂ (vals xs θ)) :
    LinearIndependent ℂ (fun p : {α : Fin D → ℕ // ∑ i, α i < a} × Fin m =>
      (∏ i, s i ^ p.1.1 i) * w0 ^ (T - ∑ i, p.1.1 i) * θ p.2) ∧
    Disjoint (Submodule.span ℂ (Set.range fun p : {α : Fin D → ℕ // ∑ i, α i < a} × Fin m =>
      (∏ i, s i ^ p.1.1 i) * w0 ^ (T - ∑ i, p.1.1 i) * θ p.2))
      (Submodule.span ℂ {g | ∃ (α : Fin D → ℕ) (f : Y → ℂ), ∑ i, α i = a ∧ f ∈ H ∧ g = (∏ i, s i ^ α i) * f}) := by
  classical
  haveI : Fintype {α : Fin D → ℕ // ∑ i, α i < a} :=
    Fintype.subtype (multiLt D a) (fun α => GlobalTheory.LeadIndep.mem_multiLt)
  have key : ∀ g : {α : Fin D → ℕ // ∑ i, α i < a} × Fin m → ℂ,
      (∑ p, g p • ((∏ i, s i ^ p.1.1 i) * w0 ^ (T - ∑ i, p.1.1 i) * θ p.2)) ∈
        Submodule.span ℂ {g | ∃ (α : Fin D → ℕ) (f : Y → ℂ), ∑ i, α i = a ∧ f ∈ H ∧
          g = (∏ i, s i ^ α i) * f} →
      ∀ p, g p = 0 := by
    intro g hg p
    have h1 := coeff_eq_zero T a xs s w0 θ H hch hθ
      (fun α k => if h : ∑ i, α i < a then g (⟨α, h⟩, k) else 0) (by
        convert hg using 1
        funext y
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Finset.prod_apply,
          Pi.pow_apply]
        rw [Finset.sum_subtype (multiLt D a) (fun α => GlobalTheory.LeadIndep.mem_multiLt),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [dif_pos i.2]
        ring)
      p.1.1 (GlobalTheory.LeadIndep.mem_multiLt.mpr p.1.2) p.2
    simpa [p.1.2] using h1
  refine ⟨Fintype.linearIndependent_iff.mpr fun g hg => key g (hg ▸ Submodule.zero_mem _), ?_⟩
  rw [Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  have h2 := key g hx'
  simp [h2]
end GlobalTheory.Shares.LeadDeep
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.L2DbarEstimates Topology Filter Asymptotics
namespace GlobalTheory.Shares.LeadDeep
theorem main : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ (N : ℕ) (wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (c1 : ℝ) (A : ArchAt h j w wF Tn c1) (t : Idx D j N → ℂ) (Fl : FlatAt h j A t) (δ : ℕ) (xs : Fin δ → R.Y) (en : Fin δ ≃ Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ), (∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩) → ∀ (m : ℕ) (θ : Fin m → R.Y → ℂ), (∀ i, θ i ∈ R.sp wF Set.univ) → LinearIndependent ℂ (vals xs θ) → LinearIndependent ℂ (R.lead w t Tn (a0 D j Tn) θ) ∧ Disjoint (Submodule.span ℂ (Set.range (R.lead w t Tn (a0 D j Tn) θ))) (R.deep w t ((recPlusN h j hj n).wF0 wL wF) (a0 D j Tn)) := by
  classical
  intro D T h j hj n R e hR N wL wF w Tn c1 A t Fl δ xs en hxs m θ hθ hli
  have hSS : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) la c
      (P : Frame X.Ψ r → ℂ), P ∈ X.SSgt la c → DifferentiableOn ℂ P X.dom := by
    intro E _ _ _ r X la c P hP
    simp only [ReciprocityTheory.ChartRestriction.G.FD.Data.SSgt, ReciprocityTheory.ChartRestriction.G.FD.Data.SS,
      ReciprocityTheory.ChartRestriction.G.FD.Data.IsBddSec, ReciprocityTheory.ChartRestriction.G.FD.Data.IsSec, Set.mem_ofPred_eq] at hP
    exact hP.1.1.1.1
  have hspan := span_readings_components D T h j hj n R e hR
  have hRs : ∀ i' y, R.s w t i' y = ∑ l, t (i', l) * rdR h j (w l) (e y).1 (e y).2.1 := by
    intro i' y
    simp only [Rdg.s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hR.2]
  have hsmem : ∀ i', R.s w t i' ∈ R.sp wL Set.univ := by
    intro i'
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨w l, Set.mem_univ _, rfl⟩)
  refine indep_disjoint Tn (a0 D j Tn) xs (fun i => R.s w t i.succ) (R.s w t 0) θ (R.sp _ Set.univ)
    (fun q => ?_) hli
  rcases hq : en q with ⟨k, i⟩
  have hx := hxs q
  rw [hq] at hx
  have hx0 : (Fl.Fl k).xs i ∈ ((T.U j T.σ₀).X k).dom := (Fl.Fl k).xs_mem i
  let φ : V (nd ((T.U j T.σ₀).X k)) → R.Y := fun z =>
    if hz : cpt ((T.U j T.σ₀).X k) ((Fl.Fl k).xs i) z ∈ ((T.U j T.σ₀).X k).dom then
      e.symm ⟨k, ⟨cpt ((T.U j T.σ₀).X k) ((Fl.Fl k).xs i) z, hz⟩⟩ else xs q
  let U : Set (V (nd ((T.U j T.σ₀).X k))) :=
    cpt ((T.U j T.σ₀).X k) ((Fl.Fl k).xs i) ⁻¹' ((T.U j T.σ₀).X k).dom
  have hU : IsOpen U := (FourierCoefficientDomain.isOpen_dom _).preimage (IW.cpt_diff _ _).continuous
  have h0U : (0 : V (nd ((T.U j T.σ₀).X k))) ∈ U := by
    simp only [U, Set.mem_preimage, IW.cpt_zero]
    exact hx0
  have heφ : ∀ z (hz : z ∈ U), e (φ z) = ⟨k, ⟨cpt ((T.U j T.σ₀).X k) ((Fl.Fl k).xs i) z, hz⟩⟩ := by
    intro z hz
    simp only [φ, dif_pos (show cpt ((T.U j T.σ₀).X k) ((Fl.Fl k).xs i) z ∈ ((T.U j T.σ₀).X k).dom from hz),
      Equiv.apply_symm_apply]
  have hφ0 : φ 0 = xs q := by
    have h0 : cpt ((T.U j T.σ₀).X k) ((Fl.Fl k).xs i) 0 ∈ ((T.U j T.σ₀).X k).dom := h0U
    simp only [φ, dif_pos h0]
    rw [Equiv.symm_apply_eq, hx]
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (IW.cpt_zero _ _)))
  have hdg : ∀ u (g : R.Y → ℂ), g ∈ R.sp u Set.univ → DifferentiableOn ℂ (fun z => g (φ z)) U := by
    intro u g hg
    obtain ⟨f, hf, hgf⟩ := (hspan u).1 g hg
    refine ((hSS _ _ _ _ _ _ (hf k)).comp (IW.cpt_diff _ _).differentiableOn (fun z hz => hz)).congr ?_
    intro z hz
    show g (φ z) = f k (cpt ((T.U j T.σ₀).X k) ((Fl.Fl k).xs i) z)
    rw [hgf, heφ z hz]
  have hseq : ∀ z ∈ U, ∀ a, R.s w t (Fin.cast (A.dim k) a).succ (φ z) =
      (Fl.Fl k).s a (cpt ((T.U j T.σ₀).X k) ((Fl.Fl k).xs i) z) := by
    intro z hz a
    rw [hRs, heφ z hz, Fl.hs]
  have hw0eq : ∀ z ∈ U, R.s w t 0 (φ z) = (Fl.Fl k).w0 (cpt ((T.U j T.σ₀).X k) ((Fl.Fl k).xs i) z) := by
    intro z hz
    rw [hRs, heφ z hz, Fl.h0]
  refine ⟨nd ((T.U j T.σ₀).X k), A.dim k, φ, U, hU, h0U, hφ0, fun k' => hdg _ _ (hsmem _),
    hdg _ _ (hsmem 0), fun i' => hdg _ _ (hθ i'), fun f hf => hdg _ f hf, ?_, ?_, ?_⟩
  · intro k'
    have h1 := hseq 0 h0U (Fin.cast (A.dim k).symm k')
    simp only [Fin.cast_cast, Fin.cast_eq_self, hφ0, IW.cpt_zero] at h1
    rw [h1]
    exact DivLC.s_xs_zero ((T.U j T.σ₀).X k) (Fl.Fl k) i _
  · have h1 := hw0eq 0 h0U
    rw [hφ0, IW.cpt_zero] at h1
    rw [h1]
    exact (Fl.Fl k).w0_ne i
  · have hev : (fun z => (WithLp.toLp 2 fun a => (fun i => R.s w t i.succ) (Fin.cast (A.dim k) a) (φ z) /
          R.s w t 0 (φ z) : V (nd ((T.U j T.σ₀).X k)))) =ᶠ[𝓝 0]
        (fun z => (WithLp.toLp 2 fun a => (Fl.Fl k).s a (cpt ((T.U j T.σ₀).X k) ((Fl.Fl k).xs i) z) /
          (Fl.Fl k).w0 (cpt ((T.U j T.σ₀).X k) ((Fl.Fl k).xs i) z) : V (nd ((T.U j T.σ₀).X k)))) := by
      filter_upwards [hU.mem_nhds h0U] with z hz
      simp only [hseq z hz, hw0eq z hz]
    rw [hev.fderiv_eq]
    exact (Fl.Fl k).coord i
end GlobalTheory.Shares.LeadDeep
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.leadingProducts_independent_modulo_deepProducts : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ (N : ℕ) (wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (c1 : ℝ) (A : ArchAt h j w wF Tn c1) (t : Idx D j N → ℂ) (Fl : FlatAt h j A t) (δ : ℕ) (xs : Fin δ → R.Y) (en : Fin δ ≃ Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ), (∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩) → ∀ (m : ℕ) (θ : Fin m → R.Y → ℂ), (∀ i, θ i ∈ R.sp wF Set.univ) → LinearIndependent ℂ (vals xs θ) → LinearIndependent ℂ (R.lead w t Tn (a0 D j Tn) θ) ∧ Disjoint (Submodule.span ℂ (Set.range (R.lead w t Tn (a0 D j Tn) θ))) (R.deep w t ((recPlusN h j hj n).wF0 wL wF) (a0 D j Tn)) := by
  first | exact @GlobalTheory.Shares.LeadDeep.main | exact GlobalTheory.Shares.LeadDeep.main | (intros; apply GlobalTheory.Shares.LeadDeep.main <;> assumption)
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.Shares
theorem points_and_interp : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ (N : ℕ) (wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (c1 : ℝ) (A : ArchAt h j w wF Tn c1) (t : Idx D j N → ℂ) (Fl : FlatAt h j A t) (δ : ℕ) (xs : Fin δ → R.Y) (en : Fin δ ≃ Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ), (∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩) → (∀ k : ℕ, RdOnto h j (addL wF wL k)) → (∀ q, R.s w t 0 (xs q) ≠ 0 ∧ ∀ i : Fin (WeightFamilies.dimY D j), R.s w t i.succ (xs q) = 0) ∧ ∀ v : Fin δ → ℂ, ∃ f ∈ R.sp wF Set.univ, ∀ q, f (xs q) = v q := by
  intro D T h j hj n R e hR N wL wF w Tn c1 A t Fl δ xs en hxs hO

  have hvan : ∀ (k : (T.U j T.σ₀).Comp) (a : Fin (nd ((T.U j T.σ₀).X k))) (p : Fin (Fl.Fl k).δ),
      (Fl.Fl k).s a ((Fl.Fl k).xs p) = 0 := by
    intro k a p
    have hb : (fun _ => (1 : Matrix (Fin D.R.r) (Fin D.R.r) ℂ) : Frame ((T.U j T.σ₀).X k).Ψ D.R.r) ∈
        Bor ((T.U j T.σ₀).X k).Ψ D.R.r := by
      intro τ
      refine ⟨?_, fun a c hca => Matrix.one_apply_ne hca.ne'⟩
      show (1 : Matrix (Fin D.R.r) (Fin D.R.r) ℂ).det ≠ 0
      simp
    have hself : (Fl.Fl k).xs p = lact 1 (rmul ((Fl.Fl k).xs p)
        (fun _ => (1 : Matrix (Fin D.R.r) (Fin D.R.r) ℂ))) := by
      funext τ a c
      simp only [lact, rmul, mat, Units.val_one, Matrix.map_one _ (map_zero τ.1) (map_one τ.1), one_mul]
      have hm : (Matrix.of ((Fl.Fl k).xs p τ) : Matrix (Fin D.R.r) (Fin D.R.r) ℂ) * 1 =
          Matrix.of ((Fl.Fl k).xs p τ) := Matrix.mul_one _
      exact (congrFun (congrFun hm a) c).symm
    exact (((Fl.Fl k).S_eq _ ((Fl.Fl k).xs_mem p)).2
      ⟨p, 1, ((T.U j T.σ₀).X k).Γ.one_mem, _, hb, hself⟩) a
  refine ⟨fun q => ⟨?_, fun i => ?_⟩, fun v => ?_⟩
  · rw [rdg_s_apply hR, hxs q]
    dsimp only
    rw [← Fl.h0]
    exact (Fl.Fl _).w0_ne _
  · rw [rdg_s_apply hR, hxs q]
    dsimp only
    have hs := Fl.hs (en q).1 (Fin.cast (A.dim (en q).1).symm i) ((Fl.Fl (en q).1).xs (en q).2)
    have hi : Fin.cast (A.dim (en q).1) (Fin.cast (A.dim (en q).1).symm i) = i := Fin.ext rfl
    rw [hi] at hs
    rw [← hs]
    exact hvan _ _ _
  ·
    have hF : ∀ k : (T.U j T.σ₀).Comp, ∃ F ∈ ((T.U j T.σ₀).X k).SSgt (A.Xa k).Fp 0,
        ∀ p, F ((Fl.Fl k).xs p) = v (en.symm ⟨k, p⟩) := by
      intro k
      obtain ⟨bb, m, h1, h2, h3⟩ := (A.mar k).1
      exact interpStatement_holds _ _ (A.Xa k) (Fl.Fl k)
        (GlobalTheory.ClosedDiscontinuity.propDisc_closed _ _)
        ⟨bb, m, h1, h2, fun x0 hx0 z hz ξ => by simpa using h3 0 (Set.mem_insert _ _) x0 hx0 z hz ξ⟩
        (A.mar k).2.2.1 (fun P hP => by simpa using (A.mar k).2.2.2.2 0 P (by simpa using hP)) _
    choose F hFmem hFval using hF
    have hO0 : RdOnto h j wF := by
      have h0 := hO 0
      rwa [addL_zero_pts] at h0
    have hf : ∀ k, F k ∈ ((T.U j T.σ₀).X k).SS (laR T j wF k) := by
      intro k
      rw [← A.hF k]
      exact (hFmem k).1
    refine ⟨_, mem_sp_of_rdOnto hR hO0 F hf, fun q => ?_⟩
    show F (e (xs q)).1 (e (xs q)).2.1 = v q
    rw [hxs q]
    exact (hFval _ _).trans (by simp)
end GlobalTheory.Shares
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.points_interpolation_genericSections : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ (N : ℕ) (wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (c1 : ℝ) (A : ArchAt h j w wF Tn c1) (t : Idx D j N → ℂ) (Fl : FlatAt h j A t) (δ : ℕ) (xs : Fin δ → R.Y) (en : Fin δ ≃ Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ), (∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩) → (∀ k : ℕ, RdOnto h j (addL wF wL k)) → (∀ q, R.s w t 0 (xs q) ≠ 0 ∧ ∀ i : Fin (WeightFamilies.dimY D j), R.s w t i.succ (xs q) = 0) ∧ ∀ v : Fin δ → ℂ, ∃ f ∈ R.sp wF Set.univ, ∀ q, f (xs q) = v q := by
  first | exact @GlobalTheory.Shares.points_and_interp | exact GlobalTheory.Shares.points_and_interp | (intros; apply GlobalTheory.Shares.points_and_interp <;> assumption)
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
theorem GlobalTheory.Shares.exists_anFacts_record : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (N : ℕ) (ka wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (CR c : ℝ), addL wF wL Tn = ka → Nonempty (ArchAt h j w wF Tn (WeightFamilies.c1 D CR Tn c j)) → (∀ k : ℕ, RdOnto h j (addL wF wL k)) → MggOnto h j CR Tn c ka → TieMaxCuspSt h j CR Tn c ka → ∃ (R : Rdg (recPlusN h j hj n)) (t : Idx D j N → ℂ) (δ : ℕ) (xs : Fin δ → R.Y), R.Generic t ∧ AnFacts R w t ka wF Tn (WeightFamilies.MggK n.base CR Tn c j ka) xs := by
  intro D T h j hj n N ka wL wF w Tn CR c hka hA hOn hM hTie
  subst hka
  obtain ⟨A⟩ := hA
  obtain ⟨R, e, hR⟩ := GlobalTheory.T.exists_base_embedding_reading_forms D T h j hj n
  obtain ⟨t, ht, ⟨Fl⟩⟩ := GlobalTheory.T.exists_algIndependent_coeffs_flatDatum D T h j hj N wL wF w Tn _ A
  classical
  let ι : Type := Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ
  have : Fintype ι := inferInstance
  let en : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let xs : Fin (Fintype.card ι) → R.Y := fun q =>
    e.symm ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩
  have hxs : ∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩ :=
    fun q => e.apply_symm_apply _
  have h1 := GlobalTheory.T.points_interpolation_genericSections D T h j hj n R e hR N wL wF w Tn _ A t Fl _ xs en hxs hOn
  refine ⟨R, t, _, xs, ?_, h1.1, h1.2,
    GlobalTheory.T.cuspForm_vanishing_at_points_mul_pow_mem_span D T h j hj n R e hR N wL wF w Tn _ A t Fl _ xs en hxs hOn,
    GlobalTheory.T.leadingProducts_independent_modulo_deepProducts D T h j hj n R e hR N wL wF w Tn _ A t Fl _ xs en hxs,
    GlobalTheory.T.archimedean_flat_decomposition_indexing D T h j hj n R e hR N wL wF w Tn _ A t Fl _ xs en hxs,
    GlobalTheory.T.finrank_lower_bound_cuspForm_vanishing_low_coeff D T h j hj n R e hR N wL wF w Tn _ A t Fl _ xs en hxs CR c rfl hM,
    GlobalTheory.T.cuspForm_vanishing_low_coeff_mem_leading_add_deep_span D T h j hj n R e hR N wL wF w Tn _ A t Fl _ xs en hxs hOn CR c rfl ?_⟩
  · intro Q hQ
    have hσ : R.σ = T.σ₀ := RingHom.ext hR.1
    rw [hσ]
    exact ht Q hQ
  · exact fun F hF => (hTie F).1 hF
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (N : ℕ) (ka wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (CR c : ℝ), addL wF wL Tn = ka → Nonempty (ArchAt h j w wF Tn (WeightFamilies.c1 D CR Tn c j)) → (∀ k : ℕ, RdOnto h j (addL wF wL k)) → MggOnto h j CR Tn c ka → TieMaxCuspSt h j CR Tn c ka → ∃ (R : Rdg (recPlusN h j hj n)) (t : Idx D j N → ℂ) (δ : ℕ) (xs : Fin δ → R.Y), R.Generic t ∧ AnFacts R w t ka wF Tn (WeightFamilies.MggK n.base CR Tn c j ka) xs := by
  first | exact @GlobalTheory.Shares.exists_anFacts_record | exact GlobalTheory.Shares.exists_anFacts_record | (intros; apply GlobalTheory.Shares.exists_anFacts_record <;> assumption)
