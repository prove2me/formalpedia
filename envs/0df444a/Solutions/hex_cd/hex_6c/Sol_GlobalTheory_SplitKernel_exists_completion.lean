-- Prove2me | solution 1 for GlobalTheory.SplitKernel.exists_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:50:20.07039+00:00
-- url     : https://prove2.me/submissions/695e4614-65f8-4edd-9fea-a7dbcfa103cf

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModel
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsion
import Theorems.hex_2a.hex_f5.Thm_GlobalTheory_SplitKernel_jet_surjective
import Theorems.hex_eb.hex_45.Thm_GlobalTheory_SplitKernel_exists_expansion
import Theorems.hex_ba.hex_51.Thm_GlobalTheory_SplitKernel_le_preimage_of_local
import Theorems.hex_a5.hex_7c.Thm_GlobalTheory_SplitKernel_subA_apply
import Theorems.hex_98.hex_ff.Thm_GlobalTheory_SplitKernel_subA_X
import Theorems.hex_f3.hex_40.Thm_GlobalTheory_SplitKernel_sub_mem_of_toJet_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f2.hex_73.Thm_GlobalTheory_JetSer_jetAlg
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_9d.hex_ae.Thm_GlobalTheory_NatFun_familyEquiv_apply
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_a5.hex_74.Thm_GlobalTheory_algHom_sub_constantCoeff_mem
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_33.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_eps
import Theorems.hex_1c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_injective
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_68.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_jetAug_alt
import Theorems.hex_27.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_pt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_c4.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_pt_right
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.NatFun.familyEquiv_apply
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitKernel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.JetSer MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev comp1)
attribute [local instance] Over.cartesianMonoidalCategory
variable {V : Type} [CommRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G] {d : ℕ}
namespace GlobalTheory.SplitKernel
theorem _root_.solution [IsLocalRing V] {x : Fam G (Fin d)} (hu : IsUnivChart G d x) :
    ∃ (C : Chart G) (σ : Γ(G.left, C.U) →ₐ[V] PS V 1 d),
      (∀ (m : ℕ) (g : PS V 1 d), ∃ s, g - σ s ∈ Ideal.span (Set.range (X : Fin 1 × Fin d → PS V 1 d)) ^ (m + 1)) ∧
      ∀ (f : G ⟶ G) (φ : Pt V 1 d), IsMapOf x x f φ → ∀ (Ω : Type) [CommRing Ω] [Algebra V Ω]
        (χ : PS V 1 d →ₐ[V] Ω), (∀ j, χ (φ j) = 0) → pt C (χ.comp σ) ≫ f = 1 := by
  obtain ⟨C⟩ := exists_chart G
  obtain ⟨τ, hτ⟩ := exists_expansion hu C
  choose h hh hτ using hτ
  have hp : ∀ j, constantCoeff (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ.pt V (n := 1) d 0 j) = 0 :=
    ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.gp_pt 0
  obtain ⟨J1, J2, J3, -, J5⟩ := jetAlg V (Fin 1 × Fin d)
  choose T hT hT' using J1
  have key : ∀ (a : Pt V 1 d) (ha : ∀ j, constantCoeff (a j) = 0) (m : ℕ)
      (ψ : JetR V (Fin d) m →ₐ[V] JetR V (Fin 1 × Fin d) m), (∀ j, ψ (zR m j) = toJet m (a j)) →
      spMap ψ ≫ x m = pt C ((T m).comp ((subA a ha).comp τ)) := fun a ha m ψ hψ => by
    rw [hh, spMap_pt]
    congr 1
    ext s
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hT, subA_apply, ← hτ,
      (J5 (Fin d) a ha m).2 ψ hψ]
  refine ⟨C, (subA _ hp).comp τ, fun m g => ?_, fun f φ hφ Ω _ _ χ hχ => ?_⟩
  · have hq : HasSubst (fun p : Fin 1 × Fin d => (X p.2 : MvPowerSeries (Fin d) V)) :=
      hasSubst_of_constantCoeff_zero fun p => by simp
    obtain ⟨s, hs⟩ := jet_surjective hu C m (h m) (hh m) (toJet m (subst (fun p : Fin 1 × Fin d => (X p.2 : MvPowerSeries (Fin d) V)) g))
    have e : subA _ hp (subst (fun p : Fin 1 × Fin d => (X p.2 : MvPowerSeries (Fin d) V)) g) = g := by
      rw [subA_apply, subst_comp_subst_apply hq (hasSubst_of_constantCoeff_zero hp)]
      have : (fun p : Fin 1 × Fin d => subst (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ.pt V (n := 1) d 0)
          (X p.2 : MvPowerSeries (Fin d) V)) = X := by
        funext ⟨i, j⟩
        rw [subst_X (hasSubst_of_constantCoeff_zero hp), Subsingleton.elim i 0]
        rfl
      rw [this]
      exact congrFun subst_self g
    refine ⟨s, ?_⟩
    have := sub_mem_of_toJet_eq (subA _ hp) (J := Ideal.span (Set.range (X : Fin 1 × Fin d → PS V 1 d)))
      (fun i => by rw [subA_X]; exact Ideal.subset_span ⟨(0, i), rfl⟩) m (hs.symm.trans (hτ m s).symm)
    rwa [e] at this
  · have hrep : Rep x (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ.pt V (n := 1) d 0)
        (fun m => pt C ((T m).comp ((subA _ hp).comp τ))) := ⟨hp, fun m => by
      obtain ⟨ψ, hψ⟩ := (J5 (Fin d) _ hp m).1
      exact ⟨ψ, hψ, (key _ hp m ψ hψ).symm⟩⟩
    have h2 := hφ.2 1 _ _ hrep
    rw [ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.gt_comp1_pt_right] at h2
    have h3 : ∀ m, spMap (T m) ≫ (pt C ((subA _ hp).comp τ) ≫ f) = pt C ((T m).comp ((subA φ hφ.1).comp τ)) :=
      fun m => by
        obtain ⟨ψ, hψ, e⟩ := h2.2 m
        rw [← Category.assoc, spMap_pt, ← key φ hφ.1 m ψ hψ]
        exact e
    have hs : Function.Surjective ((jetAug V (Fin 1 × Fin d) 0).comp (T 0)) := fun c =>
      ⟨algebraMap V _ c, AlgHom.commutes _ c⟩
    obtain ⟨h', hh'⟩ := exists_pt C (pt C ((subA _ hp).comp τ) ≫ f) (le_preimage_of_local C _ hs _ _ (by
      rw [← spMap_comp, Category.assoc, h3, spMap_pt]))
    have h4 : h' = (subA φ hφ.1).comp τ := by
      ext1 s
      refine J3 _ _ fun m => ?_
      have := h3 m
      rw [hh', spMap_pt] at this
      rw [← hT, ← hT]
      exact DFunLike.congr_fun (pt_injective C this) s
    have h5 : (jetAug V (Fin d) 0).comp (h 0) = (Algebra.ofId V V).comp (eps C) :=
      pt_injective C (by rw [← spMap_pt, ← hh, spMap_jetAug_alt hu, pt_eps])
    rw [← spMap_pt, Category.assoc, hh', h4, spMap_pt, ← pt_eps C Ω]
    congr 1
    ext s
    have h6 := GlobalTheory.algHom_sub_constantCoeff_mem (χ.comp (subA φ hφ.1)) (K := ⊥)
      (fun i => by rw [AlgHom.comp_apply, subA_X, hχ]; exact zero_mem _) (τ s)
    rw [Ideal.mem_bot, sub_eq_zero] at h6
    have h7 : constantCoeff (τ s) = eps C s := by
      rw [← ((jetAlg V (Fin d)).2.1 0 (τ s)).2, hτ]
      exact DFunLike.congr_fun h5 s
    rw [h7] at h6
    exact h6
end GlobalTheory.SplitKernel
