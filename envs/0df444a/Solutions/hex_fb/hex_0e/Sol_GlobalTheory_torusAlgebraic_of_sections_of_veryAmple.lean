-- Prove2me | solution 1 for GlobalTheory.torusAlgebraic_of_sections_of_veryAmple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:23.915575+00:00
-- url     : https://prove2.me/submissions/dc3ae697-e395-4af5-8e8b-8480bb557846

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_99.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemThetaDomainIffIsSiegelAddTranspose
import Definitions.hex_98.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsMulDotProductLeOfIsCompactThetaDomain
import Definitions.hex_33.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_DifferentiableOnThetaProdOfNormal
import Definitions.hex_89.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ClassicalThetaLevelAndLinearIndependent
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_17.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemSpanThetaOfLevel
import Definitions.hex_14.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RiemannThetaLevelOneNeZero
import Definitions.hex_39.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsApplySubSmulNeZeroAndApplyAddNeZero
import Definitions.hex_b6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MulVecOfRealVecAddMemSpanPeriodLattice
import Definitions.hex_fd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemPeriodLatticeOfThetaTranslateEqUnitMul
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_LevelThreeSeparatesPoints
import Definitions.hex_36.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_LevelThreeSeparatesTangentVectors
import Definitions.hex_6a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ThetaConeIdealIsPrimeAndRingKrullDimLe
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsPrimitiveElementDiscriminantMultiple
import Definitions.hex_bb.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsConnectedAndDenseComplHypersurface
import Definitions.hex_bd.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsMvPolynomialOfPolyBoundOffHypersurface
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsConnectedUnramifiedCoverOfIrreducible
import Definitions.hex_79.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsConnectedPrincipalOpen
import Definitions.hex_b8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_PrincipalOpenDenseComplexPoints
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsConnectedBasicOpenComplexPointsOfDense
import Definitions.hex_3f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsNhdsSubsetRange
import Definitions.hex_1e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IntegralAndRationalOfPolynomialGrowth
import Definitions.hex_14.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsIntegralAndRationalTheta
import Definitions.hex_11.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FiniteOfIsIntegralOfBirationalOfPresentation
import Definitions.hex_a8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsHomogeneousOfMemSpanPow
import Definitions.hex_9e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsHomogeneousEvalOfMulMemSpan
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_54.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsProjectiveModelPolarisedTorusThetaStatement
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EvalDivOfIsHomogeneous
import Definitions.hex_7c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_HolFamilyOfIsPullback
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniqueHomOfLocallyRegular
import Definitions.hex_07.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedTensorObjComplex
import Definitions.hex_58.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AdditionLevelTwoMul
import Definitions.hex_b2.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_LocallyOfFiniteTypeTensor
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_c7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsTestFunctionsSubsetOfMemNhds
import Definitions.hex_ea.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEtaleCoordsVanishing
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqMulOfMemSpan
import Definitions.hex_0b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsMemThetaLevelCharApplyNeZero
import Definitions.hex_89.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfComplexPoints
import Definitions.hex_d4.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RelAmpleThetaBundleProjectiveModelStatement
import Definitions.hex_3e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqZeroOfAffine
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_98.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePointsStatement
import Definitions.hex_d9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_KrullDimLEAndIsLocalRingQuotientPow
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_8d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslationFixingBundleArtinPointEqOneStatement
import Definitions.hex_77.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemPeriodLatticeOfExpThetaLinForm
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AppellHumbertNormalFormOfLinearExponent
import Definitions.hex_3f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ReFormPosOfThetaNeZero
import Definitions.hex_9a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsThetaSeriesApplyNeZeroOfLargeFormStatement
import Definitions.hex_7b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsComplementaryThetaOfLinearMap
import Definitions.hex_2e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsTopLePreimageOfISupEqTop
import Definitions.hex_2e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_PolarisedTorusAlgebraicOfParts
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_3f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TorusAlgebraicOfSectionsOfVeryAmple
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_ClassicalTheta_card_le_pow_of_linearIndependent
import Theorems.hex_07.hex_ea.Thm_GlobalTheory_FiniteCoverGrowth_integral_and_rational_of_polynomial_growth
import Theorems.hex_cf.hex_c3.Thm_GlobalTheory_HolChart_exists_holomorphic_chart
import Theorems.hex_b6.hex_e4.Thm_GlobalTheory_ProjModelDim_isAbelianScheme_and_dim
import Theorems.hex_9e.hex_19.Thm_GlobalTheory_SmoothDim_ringKrullDim_affineOpen
import Theorems.hex_f7.hex_20.Thm_GlobalTheory_T_exists_projectiveModel_polarisedTorus_theta
import Theorems.hex_fe.hex_80.Thm_GlobalTheory_T_exists_thetaSeries_apply_ne_zero_of_large_form
import Theorems.hex_1d.hex_66.Thm_GlobalTheory_T_relAmple_thetaBundle_projectiveModel
import Theorems.hex_19.hex_44.Thm_GlobalTheory_T_translate_trivial_eq_one_of_finiteType_points
import Theorems.hex_ab.hex_07.Thm_GlobalTheory_T_translation_fixing_bundle_artin_point_eq_one
import Theorems.hex_45.hex_81.Thm_GlobalTheory_TangentOrigin_tangent_bijection_of_values
import Theorems.hex_69.hex_07.Thm_GlobalTheory_ThetaAddition_addition_level_two_mul
import Theorems.hex_0d.hex_f7.Thm_GlobalTheory_ThetaBundleSym_rigidified_sym_section
import Theorems.hex_c8.hex_f9.Thm_GlobalTheory_ThetaPositivity_re_form_pos_of_theta_ne_zero
import Theorems.hex_df.hex_3a.Thm_GlobalTheory_ThetaRational_isIntegral_and_rational_theta
import Theorems.hex_e2.hex_a9.Thm_GlobalTheory_ThetaSeparation_level_three_separates_points
import Theorems.hex_1a.hex_34.Thm_GlobalTheory_ThetaSpan_mem_span_theta_of_level
import Theorems.hex_0f.hex_82.Thm_GlobalTheory_ThetaTangent_level_three_separates_tangent_vectors
import Theorems.hex_08.hex_fd.Thm_GlobalTheory_TorusAlg_mem_periodLattice_iff
import Theorems.hex_7d.hex_86.Thm_GlobalTheory_appellHumbert_normal_form_of_linear_exponent
import Theorems.hex_32.hex_17.Thm_GlobalTheory_classicalTheta_level_and_linearIndependent
import Theorems.hex_b7.hex_ca.Thm_GlobalTheory_entire_periodic_eq_zero_of_fourierCoeff_eq_zero
import Theorems.hex_f9.hex_99.Thm_GlobalTheory_existsUnique_hom_of_locally_regular
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_existsUnique_point_of_ringHom
import Theorems.hex_e6.hex_33.Thm_GlobalTheory_exists_complementary_theta_of_linear_map
import Theorems.hex_0b.hex_15.Thm_GlobalTheory_exists_coord_adapted
import Theorems.hex_8f.hex_ae.Thm_GlobalTheory_exists_holomorphic_section_of_etale
import Theorems.hex_97.hex_3c.Thm_GlobalTheory_exists_isConnected_principalOpen
import Theorems.hex_0e.hex_80.Thm_GlobalTheory_exists_isMonHom_of_map_periodLattice
import Theorems.hex_e7.hex_c6.Thm_GlobalTheory_exists_level_apply_ne_zero_of_two_le
import Theorems.hex_b4.hex_03.Thm_GlobalTheory_exists_mvPolynomial_of_poly_bound_off_hypersurface
import Theorems.hex_e5.hex_c7.Thm_GlobalTheory_exists_ofRealVec_of_half
import Theorems.hex_a3.hex_de.Thm_GlobalTheory_exists_thetaBundle_holUnif
import Theorems.hex_d7.hex_ab.Thm_GlobalTheory_fderiv_eq_mul_of_ratio
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_finite_of_isIntegral_of_birational_of_presentation
import Theorems.hex_51.hex_eb.Thm_GlobalTheory_fourierCoeff_unitCube_translate_of_entire_periodic
import Theorems.hex_2d.hex_81.Thm_GlobalTheory_holFamily_lift
import Theorems.hex_a4.hex_38.Thm_GlobalTheory_isConnected_and_dense_compl_hypersurface
import Theorems.hex_47.hex_02.Thm_GlobalTheory_isConnected_basicOpen_complexPoints_of_dense
import Theorems.hex_41.hex_af.Thm_GlobalTheory_isConnected_unramified_cover_of_irreducible
import Theorems.hex_a8.hex_ed.Thm_GlobalTheory_isReduced_tensorObj_complex
import Theorems.hex_a6.hex_01.Thm_GlobalTheory_kTriv_of_global
import Theorems.hex_8b.hex_ae.Thm_GlobalTheory_mem_periodLattice_of_theta_translate_eq_unit_mul
import Theorems.hex_41.hex_f2.Thm_GlobalTheory_noetherNormalization_primitive
import Theorems.hex_15.hex_84.Thm_GlobalTheory_periodLattice_isLattice_of_mem_siegelH
import Theorems.hex_55.hex_87.Thm_GlobalTheory_principalOpen_dense_complexPoints
import Theorems.hex_fb.hex_e4.Thm_GlobalTheory_riemannTheta_level_one_ne_zero
import Theorems.hex_c8.hex_30.Thm_GlobalTheory_siegelSubDomain_and_domainOpen
import Theorems.hex_e1.hex_d5.Thm_GlobalTheory_thetaBundle_kTriv
import Theorems.hex_19.hex_74.Thm_GlobalTheory_thetaChar_ofRealVec_eq_theta
import Theorems.hex_11.hex_11.Thm_GlobalTheory_thetaConeIdeal_isPrime_and_ringKrullDim_le
import Theorems.hex_f5.hex_89.Thm_GlobalTheory_thetaCone_eq_zeroLocus
import Theorems.hex_d1.hex_3f.Thm_GlobalTheory_thetaHolo_of_domainOpen_of_mTest
import Theorems.hex_ce.hex_ae.Thm_GlobalTheory_thetaMTest_and_thetaSummable
import Theorems.hex_76.hex_ad.Thm_GlobalTheory_thetaModel_groupLaw
import Theorems.hex_81.hex_8c.Thm_GlobalTheory_theta_projectiveNormality_even
import Theorems.hex_06.hex_59.Thm_GlobalTheory_theta_quotient_regular
import Theorems.hex_ad.hex_85.Thm_GlobalTheory_theta_ring_generated_in_degree_one
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_d9.hex_91.Thm_GlobalTheory_translDiff_triv_of_artin_local
import Theorems.hex_ad.hex_8c.Thm_P2M_GlobalTheory_ComplexPoints_eq_of_valAt__eq_437ab7d0d2f0
import Theorems.hex_2c.hex_8c.Thm_P2M_GlobalTheory_eq_of_valAt__eq_229a7b1c0d79
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__rules_bb0546efa0f1
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    (∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), τ ∈ SiegelH (Fin g) → ∀ N : ℕ, 3 ≤ N → ∀ (X
        : Over (Sp ℂ)) (ex : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ X)) (D : (Fin g → Fin
        N) → X.left.Opens), (IsIntegral X.left ∧ IsProper X.hom ∧ Function.Surjective ex ∧
        (∀ z z', ex z = ex z' ↔ z - z' ∈ periodLattice τ) ∧ (∀ (U : (X).left.Opens) (f : Γ((X).left,
        U)), IsOpen {w | w ∈ (Set.univ : Set (Fin g → ℂ)) ∧ ⊤ ≤ (ex
        w).left ⁻¹ᵁ U} ∧ DifferentiableOn ℂ (fun w => valAt' (ex w).left U f) {w | w ∈ (Set.univ
        : Set (Fin g → ℂ)) ∧ ⊤ ≤ (ex w).left ⁻¹ᵁ U}) ∧ (∀ c, IsAffineOpen (D
        c) ∧ ringKrullDim Γ(X.left, D c) ≤ g ∧ (∀ z, ⊤ ≤ (ex z).left ⁻¹ᵁ D c ↔ theta (fun i => ((c i
        : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ) ≠ 0) ∧ ∃ r : (Fin g → Fin N) → Γ(X.left, D
        c), (∀ c' z, theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) •
        τ) ≠ 0 → valAt' (ex z).left (D c) (r c') = theta (fun i => ((c' i : ℕ) : ℝ) / N) 0 ((N : ℂ)
        • z) ((N : ℂ) • τ) / theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) •
        τ)) ∧ ∀ f : Γ(X.left, D c), ∃ F : MvPolynomial (Fin g → Fin
        N) ℂ, f = MvPolynomial.eval₂ (RingHom.comp (X.hom.appLE ⊤ _ le_top).hom (Scheme.ΓSpecIso
        (CommRingCat.of ℂ)).inv.hom) r F) ∧ (⨆ c, D c = ⊤)) → (∀ (d : ℕ) (p q : (Fin g →
        ℂ) → ℂ), (Differentiable ℂ p ∧ ∀ (n n' : Fin g → ℤ) z, p (z + τ *ᵥ ofIntVec n + ofIntVec
        n') = eC (-((N * d : ℕ) : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ
        z)) * p z) → (Differentiable ℂ q ∧ ∀ (n n' : Fin g → ℤ) z, q (z + τ *ᵥ ofIntVec n + ofIntVec
        n') = eC (-((N * d : ℕ) : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ
        z)) * q z) → ∃ (U : X.left.Opens) (φ : Γ(X.left, U)), ∀ z, (⊤ ≤ (ex z).left ⁻¹ᵁ U ↔ q z ≠
        0) ∧ (q z ≠ 0 → valAt' (ex z).left U φ = p z / q z)) → Even N → ∀ [GrpObj X], (∀ z w, ex (z
        +
        w) = ex z * ex w) → ∀ a b : Fin g → ℝ, (∀ i, a i = 0 ∨ a i = 1 / 2) → (∀ i, b i = 0 ∨ b i = 1 / 2) → ∀ (L
        : LB X.left) (u : HolUnif X L g), L.IsLB → (u.ex = ex ∧ (∀ z, z ∈ u.Λ ↔ z ∈ periodLattice τ)
        ∧ (∀ (n n' : Fin g → ℤ) i z, ⊤ ≤ (ex
        z).left ⁻¹ᵁ L.U i → u.fr i z = autFactor a b τ n n' z * u.fr i (z + τ *ᵥ ofIntVec n +
        ofIntVec n')) ∧ (∀ i, ∃ h F : (Fin g → ℂ) → ℂ, (Differentiable ℂ h ∧ ∀ (n n'
        : Fin g → ℤ) z, h (z + τ *ᵥ ofIntVec n + ofIntVec n') = eC (-(N : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ
        ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) * h z) ∧ Differentiable ℂ F ∧ (∀ (n n'
        : Fin g → ℤ) z, F (z + τ *ᵥ ofIntVec n + ofIntVec n') = autFactor a b τ n n' z * eC (-(N
        : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) * F z) ∧ ∀ z, (⊤ ≤ (ex
        z).left ⁻¹ᵁ L.U i ↔ h z ≠ 0 ∧ F z ≠
        0) ∧ u.fr i z = h z / F z)) → IsAbelianScheme X → SmoothOfRelativeDimension g X.hom → (∀ n : ℕ, (∀ s, ∃! θ, θ ∈ thetaLevelChar a b n τ ∧ u.IsFnPow n s θ) ∧ ∀ θ ∈ thetaLevelChar a b n τ, ∃! s, u.IsFnPow n s θ)) → (∀ (g
        : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), τ ∈ SiegelH (Fin g) → ∀ N : ℕ, 3 ≤ N → ∀ (X : Over (Sp
        ℂ)) (ex : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ X)) (D : (Fin g → Fin
        N) → X.left.Opens), (IsIntegral X.left ∧ IsProper X.hom ∧ Function.Surjective ex ∧
        (∀ z z', ex z = ex z' ↔ z - z' ∈ periodLattice τ) ∧ (∀ (U : (X).left.Opens) (f : Γ((X).left,
        U)), IsOpen {w | w ∈ (Set.univ : Set (Fin g → ℂ)) ∧ ⊤ ≤ (ex
        w).left ⁻¹ᵁ U} ∧ DifferentiableOn ℂ (fun w => valAt' (ex w).left U f) {w | w ∈ (Set.univ
        : Set (Fin g → ℂ)) ∧ ⊤ ≤ (ex w).left ⁻¹ᵁ U}) ∧ (∀ c, IsAffineOpen (D
        c) ∧ ringKrullDim Γ(X.left, D c) ≤ g ∧ (∀ z, ⊤ ≤ (ex z).left ⁻¹ᵁ D c ↔ theta (fun i => ((c i
        : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • τ) ≠ 0) ∧ ∃ r : (Fin g → Fin N) → Γ(X.left, D
        c), (∀ c' z, theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) •
        τ) ≠ 0 → valAt' (ex z).left (D c) (r c') = theta (fun i => ((c' i : ℕ) : ℝ) / N) 0 ((N : ℂ)
        • z) ((N : ℂ) • τ) / theta (fun i => ((c i : ℕ) : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) •
        τ)) ∧ ∀ f : Γ(X.left, D c), ∃ F : MvPolynomial (Fin g → Fin
        N) ℂ, f = MvPolynomial.eval₂ (RingHom.comp (X.hom.appLE ⊤ _ le_top).hom (Scheme.ΓSpecIso
        (CommRingCat.of ℂ)).inv.hom) r F) ∧ (⨆ c, D c = ⊤)) → (∀ (d : ℕ) (p q : (Fin g →
        ℂ) → ℂ), (Differentiable ℂ p ∧ ∀ (n n' : Fin g → ℤ) z, p (z + τ *ᵥ ofIntVec n + ofIntVec
        n') = eC (-((N * d : ℕ) : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ
        z)) * p z) → (Differentiable ℂ q ∧ ∀ (n n' : Fin g → ℤ) z, q (z + τ *ᵥ ofIntVec n + ofIntVec
        n') = eC (-((N * d : ℕ) : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ
        z)) * q z) → ∃ (U : X.left.Opens) (φ : Γ(X.left, U)), ∀ z, (⊤ ≤ (ex z).left ⁻¹ᵁ U ↔ q z ≠
        0) ∧ (q z ≠ 0 → valAt' (ex z).left U φ = p z / q z)) → Even N → ∀ [GrpObj X], (∀ z w, ex (z
        +
        w) = ex z * ex w) → ∀ a b : Fin g → ℝ, (∀ i, a i = 0 ∨ a i = 1 / 2) → (∀ i, b i = 0 ∨ b i = 1 / 2) → ∀ (L
        : LB X.left) (u : HolUnif X L g), L.IsLB → (u.ex = ex ∧ (∀ z, z ∈ u.Λ ↔ z ∈ periodLattice τ)
        ∧ (∀ (n n' : Fin g → ℤ) i z, ⊤ ≤ (ex
        z).left ⁻¹ᵁ L.U i → u.fr i z = autFactor a b τ n n' z * u.fr i (z + τ *ᵥ ofIntVec n +
        ofIntVec n')) ∧ (∀ i, ∃ h F : (Fin g → ℂ) → ℂ, (Differentiable ℂ h ∧ ∀ (n n'
        : Fin g → ℤ) z, h (z + τ *ᵥ ofIntVec n + ofIntVec n') = eC (-(N : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ
        ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) * h z) ∧ Differentiable ℂ F ∧ (∀ (n n'
        : Fin g → ℤ) z, F (z + τ *ᵥ ofIntVec n + ofIntVec n') = autFactor a b τ n n' z * eC (-(N
        : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) * F z) ∧ ∀ z, (⊤ ≤ (ex
        z).left ⁻¹ᵁ L.U i ↔ h z ≠ 0 ∧ F z ≠
        0) ∧ u.fr i z = h z / F z)) → IsAbelianScheme X → SmoothOfRelativeDimension g X.hom → (∀ n : ℕ, (∀ s, ∃! θ, θ ∈ thetaLevelChar a b n τ ∧ u.IsFnPow n s θ) ∧ ∀ θ ∈ thetaLevelChar a b n τ, ∃! s, u.IsFnPow n s θ) → ∀ M : ℕ, 3 ≤ M → Out.VeryAmpleAt X L M) → TorusAlgebraic := by
  intro hsec hva g τ a₀ b₀ hs hp ha₀ hb₀
  have f0 := @GlobalTheory.siegelSubDomain_and_domainOpen
  have f1 := @GlobalTheory.thetaMTest_and_thetaSummable
  have f2 := @GlobalTheory.thetaHolo_of_domainOpen_of_mTest f0.2 f1.1
  have f3 := @GlobalTheory.classicalTheta_level_and_linearIndependent f0.1 f2 f1.1
  have f4 := @GlobalTheory.fourierCoeff_unitCube_translate_of_entire_periodic
  have f5 := @GlobalTheory.entire_periodic_eq_zero_of_fourierCoeff_eq_zero f4
  have f6 := @GlobalTheory.ClassicalTheta.card_le_pow_of_linearIndependent f4 f5
  have f7 := @GlobalTheory.ThetaSpan.mem_span_theta_of_level f6 f3
  have f8 := @GlobalTheory.riemannTheta_level_one_ne_zero f3
  have f9 := @GlobalTheory.exists_level_apply_ne_zero_of_two_le f8
  have f10 := @GlobalTheory.periodLattice_isLattice_of_mem_siegelH
  have f11 := @GlobalTheory.mem_periodLattice_of_theta_translate_eq_unit_mul f8 f10
  have f12 := @GlobalTheory.ThetaSeparation.level_three_separates_points f8 f11
  have f13 := @GlobalTheory.ThetaTangent.level_three_separates_tangent_vectors f8 f11 f10
  have f14 := @GlobalTheory.thetaConeIdeal_isPrime_and_ringKrullDim_le f3 f6
  have f15 := @GlobalTheory.noetherNormalization_primitive
  have f16 := @GlobalTheory.isConnected_and_dense_compl_hypersurface
  have f17 := @GlobalTheory.exists_mvPolynomial_of_poly_bound_off_hypersurface
  have f18 := @GlobalTheory.isConnected_unramified_cover_of_irreducible f16 f17
  have f19 := @GlobalTheory.exists_isConnected_principalOpen f15 f18
  have f20 := @GlobalTheory.principalOpen_dense_complexPoints f15 f16
  have f21 := @GlobalTheory.isConnected_basicOpen_complexPoints_of_dense f19 f20
  have f22 := @GlobalTheory.thetaCone_eq_zeroLocus f3 f7 f9 f13 f10 f14 f15 f21 f20
  have f23 := @GlobalTheory.FiniteCoverGrowth.integral_and_rational_of_polynomial_growth f16 f17
  have f24 := @GlobalTheory.ThetaRational.isIntegral_and_rational_theta f3 f7 f9 f12 f13 f10 f14 f22 f15 f23
  have f25 := @GlobalTheory.finite_of_isIntegral_of_birational_of_presentation f15
  have f26 := @GlobalTheory.theta_ring_generated_in_degree_one f3 f7 f24 f25
  have f27 := @GlobalTheory.theta_projectiveNormality_even f3 f7 f26
  have f28 := @GlobalTheory.existsUnique_point_of_ringHom
  have f29 := @GlobalTheory.T.exists_projectiveModel_polarisedTorus_theta f28 f3 f7 f9 f12 f14 f22
  have f30 := @GlobalTheory.valAt'_rules
  have f31 := @GlobalTheory.eq_of_valAt'_eq f30 f28
  have f32 := @GlobalTheory.theta_quotient_regular f31
  have f33 := @GlobalTheory.holFamily_lift f30
  have f34 := @GlobalTheory.existsUnique_hom_of_locally_regular f28 f31
  have f35 := @GlobalTheory.isReduced_tensorObj_complex
  have f36 := @GlobalTheory.ThetaAddition.addition_level_two_mul f3 f7
  have f37 := @GlobalTheory.thetaModel_groupLaw f33 f31 f34 f35 f36 f3 f7 f9 f10
  have f38 := @GlobalTheory.SmoothDim.ringKrullDim_affineOpen
  have f39 := @GlobalTheory.exists_holomorphic_section_of_etale
  have f40 := @GlobalTheory.HolChart.exists_holomorphic_chart f30 f28 f39
  have f41 := @GlobalTheory.ProjModelDim.isAbelianScheme_and_dim f38 f40 f3 f7 f13
  have f42 := @GlobalTheory.exists_thetaBundle_holUnif f31 f0.1 f2 f8 f10
  have f43 := @GlobalTheory.ThetaBundleSym.rigidified_sym_section f31 f0.1 f2
  have f44 := @GlobalTheory.T.relAmple_thetaBundle_projectiveModel f31 f3
  have f45 := @GlobalTheory.exists_coord_adapted f40
  have f46 := @GlobalTheory.kTriv_of_global
  have f47 := @GlobalTheory.T.translate_trivial_eq_one_of_finiteType_points
  have f48 := @GlobalTheory.translDiff_triv_of_artin_local
  have f49 := @GlobalTheory.TangentOrigin.tangent_bijection_of_values f30
  have f50 := @GlobalTheory.T.translation_fixing_bundle_artin_point_eq_one f33 f49
  have f51 := @GlobalTheory.thetaBundle_kTriv f10 f13 f3 f7 f45 f46 f47 f48 f50
  have f52 := @GlobalTheory.appellHumbert_normal_form_of_linear_exponent
  have f53 := @GlobalTheory.ThetaPositivity.re_form_pos_of_theta_ne_zero
  have f54 := @GlobalTheory.T.exists_thetaSeries_apply_ne_zero_of_large_form
  have f55 := @GlobalTheory.exists_complementary_theta_of_linear_map f10 f8 f52 f53 f54
  have f56 := @GlobalTheory.exists_isMonHom_of_map_periodLattice f31 f34 f35 f55 f3
  have hτ : τ ∈ SiegelH (Fin g) := ⟨hs, hp⟩
  obtain ⟨a, ha, rfl⟩ := exists_ofRealVec_of_half a₀ ha₀
  obtain ⟨b, hb, rfl⟩ := exists_ofRealVec_of_half b₀ hb₀
  have ea : (fun i => (ofRealVec a i).re) = a := funext fun i => Complex.ofReal_re _
  have eb : (fun i => (ofRealVec b i).re) = b := funext fun i => Complex.ofReal_re _
  rw [ea, eb]
  obtain ⟨N, hN, hE, hgen⟩ := f27 g τ hτ
  obtain ⟨X, ex, D, hX⟩ := f29 g τ hτ N hN
  have hq := f32 g τ hτ N hN hgen X ex D hX
  obtain ⟨inst, hc, hadd⟩ := f37 g τ hτ N hN X ex D hX hq
  obtain ⟨hab, hsm⟩ := f41 g τ hτ N hN X ex D hX hq hc
  obtain ⟨L, u, hL, hu⟩ := f42 g τ hτ N hN X ex D hX hq hE hadd a b ha hb
  obtain ⟨hr, hsy, th, hth⟩ := f43 g τ hτ N hN X ex D hX hq hE hadd a b ha hb L u hL hu
  have ham := f44 g τ hτ N hN X ex D hX hq hE hadd a b ha hb L u hL hu
  have hk := f51 g τ hτ N hN X ex D hX hq hE hadd a b ha hb L u hL hu hab hsm
  have hend := f56 g τ hτ N hN X ex D hX hq hadd
  have hs' := hsec g τ hτ N hN X ex D hX hq hE hadd a b ha hb L u hL hu hab hsm
  have hv' := hva g τ hτ N hN X ex D hX hq hE hadd a b ha hb L u hL hu hab hsm hs'
  obtain ⟨hex, hΛ, -⟩ := hu
  subst hex
  have htan : (∀ v, IsTangent v → ∃! w, u.IsDiff w v) ∧ ∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v := by
    refine f49 X L g u (f45 X L g u hsm fun w hw => ?_)
    obtain ⟨-, -, -, -, -, hD, hcov⟩ := hX
    have hN1 : 1 ≤ N := by omega
    have hmem : (u.ex 0).left (default : PrimeSpectrum ℂ) ∈ ⨆ c, D c := by rw [hcov]; trivial
    obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.1 hmem
    have hc' := (top_le_preimage_iff_mem _ _).2 hc
    obtain ⟨-, -, hDc, r, hr, -⟩ := hD c
    exact f13 g τ hτ N hN 0 w _ fun f hf => fderiv_eq_mul_of_ratio _
      (fun c => ((f3 g τ hτ N hN1).1 c).1) c 0 w ((hDc 0).1 hc')
      (fun c' z => valAt' (u.ex z).left (D c) (r c')) hr (fun c' => hw _ _ hc') f (f7 g τ hτ N hN1 f hf)
  refine ⟨{ A := X, isAb := hab, g := g, smoothDim := hsm, L := L, isLB := hL, rigid := hr, sym := hsy,
            ample := ham, ktriv := hk }, u, th, rfl, fun z => (hΛ z).trans (TorusAlg.mem_periodLattice_iff z),
    htan, ?_, hs', hv', fun F hF => ?_⟩
  · rw [thetaChar_ofRealVec_eq_theta]
    exact hth
  · exact hend F fun l hl => (hΛ _).1 (hF l ((hΛ _).2 hl))
end GlobalTheory
