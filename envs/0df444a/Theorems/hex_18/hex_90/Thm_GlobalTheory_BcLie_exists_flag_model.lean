-- Prove2me | Theorems.hex_18.hex_90.Thm_GlobalTheory_BcLie_exists_flag_model
-- name    : GlobalTheory.BcLie.exists_flag_model
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T06:46:06.94516+00:00
-- url     : https://prove2.me/theorems/18903bf3-1ade-5ac2-8876-f4414f37a395
-- title:
--   Bc Lie: exists flag model
-- statement:
--   The Bc Lie construction uses the exists flag model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/NonemptyBunModel.lean#L125-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/NonemptyBunModel.lean#L125-L165

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsIsMapToFn
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_44.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleExistsArithmeticVarietyAltAlt
import Definitions.hex_e5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimEqDimGrAdd
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_9c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeComparisonRootMetrics
import Definitions.hex_6d.hex_27.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsTrueModelOver
import Definitions.hex_46.hex_17.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsVectorBundleGluing
import Definitions.hex_7a.hex_95.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericChart
import Definitions.hex_93.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericChartNorm
import Definitions.hex_d0.hex_8f.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericValuation
import Definitions.hex_2f.hex_da.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericIntegral
import Definitions.hex_bc.hex_f1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsGradedSectionFlag
import Definitions.hex_1e.hex_4f.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisor
import Definitions.hex_2a.hex_62.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisorMetric
import Definitions.hex_c4.hex_d8.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisorAlt
import Definitions.hex_c4.hex_cc.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCompactVectorBundle
import Definitions.hex_cb.hex_1f.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagConnectionAdapted
import Definitions.hex_c7.hex_49.Def_Development_AutomorphicArithmetic_DivisorFrames_IsPullbackOfUniquePoints
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCompactTriangularOver
import Definitions.hex_40.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagPolynomialDimension
import Definitions.hex_a4.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericFrameTrueModel
import Definitions.hex_87.hex_6f.Def_Development_AutomorphicArithmetic_DivisorFrames_SmoothFrameGeneric
import Definitions.hex_20.hex_04.Def_Development_AutomorphicArithmetic_DivisorFrames_EmbeddingBijectiveMultiplicity
import Definitions.hex_d5.hex_13.Def_Development_AutomorphicArithmetic_DivisorFrames_EigenvarietyOverFrame
import Definitions.hex_43.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_EigenvarietyOverFrameAlt
import Definitions.hex_ae.hex_8e.Def_Development_AutomorphicArithmetic_LocalEmbeddings_NonemptyBunModel
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_aa.hex_5b.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_dual
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_d8.hex_84.Thm_GlobalTheory_CoverNorm_Norms_dual
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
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
import Theorems.hex_b1.hex_32.Thm_P2M_PI_UnitaryGroupMassFormula_TayInvPow_main__b5d589cc85a4
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_e6.hex_87.Thm_P2M_UpperTheory_Reformulated_B_CommonEigenvectorInInvariantSubmodule_exists_common_eigenvector__427db1b2b1fd
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_02.hex_5c.Thm_P2M_UpperTheory_Reformulated_B_DoubleSumDiagonalOffDiagonal_main__4b070f59598e
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_19.Thm_P2M_UpperTheory_Reformulated_B_NormLeOneOfMonicRoot_norm_le_one_of_monic_root__86b9da74710a
import Theorems.hex_54.hex_61.Thm_P2M_UpperTheory_Reformulated_B_OneParameterGroupDifferentiableAtZero_main__3d69916e5d32
import Theorems.hex_a7.hex_f0.Thm_P2M_UpperTheory_Reformulated_B_Qe29_aux3__d512ddf68d0d
import Theorems.hex_72.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_Qe29_isotypic_stable_gl_operator__5e779e4dc8f2
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_34.hex_5a.Thm_P2M_UpperTheory_Reformulated_B_Qf30_aux3__19f76c723558
import Theorems.hex_c0.hex_6b.Thm_P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027
import Theorems.hex_de.hex_4a.Thm_P2M_UpperTheory_Reformulated_B_Qf7_aux2__61345cdc13ec
import Theorems.hex_7e.hex_33.Thm_P2M_UpperTheory_Reformulated_B_Qf7_weight_components_mem_invariant__b20c2af41533
import Theorems.hex_3b.hex_84.Thm_P2M_UpperTheory_Reformulated_B_Qh28_aux3__7424f9eac492
import Theorems.hex_f0.hex_fd.Thm_P2M_UpperTheory_Reformulated_B_Qh28_isotypic_stable_operator__eba46ace8303
import Theorems.hex_bf.hex_f4.Thm_P2M_UpperTheory_Reformulated_B_Qi25_sum__8f7927b3f793
import Theorems.hex_64.hex_82.Thm_P2M_UpperTheory_Reformulated_B_Qi39_det_norm_le__ef491038fe38
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_28.hex_99.Thm_P2M_UpperTheory_Reformulated_B_Qk30_aux3__df6134d3b073
import Theorems.hex_9d.hex_d9.Thm_P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_6e.hex_e3.Thm_P2M_coeffInversePowerFacts__edc161e1953a
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.VB GlobalTheory.TangentOrigin GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.BcLie GlobalTheory.CovTest GlobalTheory.Mean4O GlobalTheory.Cartier GlobalTheory.TrueCx
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BcLie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F}
variable {O : Type} [CommRing O] {β : O →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}

theorem GlobalTheory.BcLie.exists_flag_model (C : FlagCpt Z e) (B : Var F) (ρB : B.X ⟶ gen Z) (f : C.Y.X ⟶ B.X) (φ : B.Fn →+* C.Y.Fn)
    (hf : IsOver e ρB C.π f φ) (hρ : ρB ≫ genStr Z ≫ spMap e.toRingHom = B.str) (g : GenFrame e ρB)
    (g' : GenFrame e C.π) (hg : g.IsMap φ g') {ι : Type} (emb : ι → (E →+* ℂ)) (hemb : Function.Bijective emb)
    (dual : ι → Bool) (N : GlobalTheory.TrueGeo.Model B) (M : ι → N.X.Modules) (hM : ∀ a, IsVB (M a) (Dw.mult (emb a)))
    (A : ∀ a, Chart (M a) (Dw.mult (emb a)) → Matrix _ _ B.Fn) (hA : ∀ a, IsLie g (emb a) N.j (dual a) (A a))
    (X : Scheme.{0}) (π : X ⟶ N.X) (fl : ∀ a, Vert.Flag ((Scheme.Modules.pullback π).obj (M a)) (Dw.mult (emb a)))
    (hfl : IsFlagBundle π M (fun a => Dw.mult (emb a)) fl) (d : ℕ) (ar : IsArithVar (π ≫ N.p) d)
    (hX : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X)
    (hl : ∀ (K : Type) [Field K] [IsAlgClosed K] (χ : c.F →+* K) (x : Sp K ⟶ B.X), x ≫ ρB ≫ genStr Z = spMap χ →
      ∀ k : EigFrame Z χ (x ≫ ρB ≫ genι Z), ∃! p : Sp K ⟶ C.Y.X, p ≫ f = x ∧ C.Carries p k) :
    ∃ (j : C.Y.X ⟶ X) (_ : j ≫ π = f ≫ N.j) (A' : ∀ a, Chart ((Scheme.Modules.pullback π).obj (M a)) (Dw.mult (emb a)) →
        Matrix _ _ C.Y.Fn), IsPullback j C.Y.str (π ≫ N.p) (spMap (algebraMap (𝓞 F) F)) ∧
      ∀ a, IsLie C.f0 (emb a) j (dual a) (A' a) ∧ IsPullCo N.j π (hM a) (dual a) φ g' C.f0 (A a) (A' a) ∧
        IsFlag (genericPt C.Y ≫ j) (dual a) (A' a) (fl a) := by sorry
