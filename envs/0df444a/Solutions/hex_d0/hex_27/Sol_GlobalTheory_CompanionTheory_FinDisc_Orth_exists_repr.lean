-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinDisc.Orth.exists_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:55:25.853512+00:00
-- url     : https://prove2.me/submissions/40470547-ef0b-4539-941a-83b5706f668d

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_b0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrableSmoothSubmoduleGL
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_db.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRightInvariantStatement
import Definitions.hex_3a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralEqL2InnerStatement
import Definitions.hex_0f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslateIsometryStatement
import Definitions.hex_46.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieSkewAdjointBisStatement
import Definitions.hex_b7.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentationUnitaryAverageStatement
import Definitions.hex_d9.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantProjectionStatement
import Definitions.hex_d7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteDimCompactStableStatement
import Definitions.hex_78.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenCompactSubgroupLeStatement
import Definitions.hex_e3.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalOfNonIsomorphic
import Theorems.hex_09.hex_8c.Thm_GlobalTheory_CompanionTheory_FinDisc_Orth_mem_l2_of_discrete
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4b.hex_b0.Thm_GlobalTheory_Chain_LiftReg_Tame_comp
import Theorems.hex_01.hex_66.Thm_GlobalTheory_CompanionTheory_AdmDiscFin_admissible_discrete_spaces
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_49.hex_14.Thm_GlobalTheory_KinfCompactness_compactSpace_Kinf
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_ad.hex_a0.Thm_GlobalTheory_T_exists_finite_dim_compact_stable
import Theorems.hex_b9.hex_d6.Thm_GlobalTheory_T_exists_invariant_projection
import Theorems.hex_a1.hex_81.Thm_GlobalTheory_T_exists_open_compact_subgroup_le
import Theorems.hex_e7.hex_79.Thm_GlobalTheory_T_representation_unitary_average
import Theorems.hex_77.hex_ad.Thm_GlobalTheory_T_right_translate_isometry
import Theorems.hex_a5.hex_bb.Thm_GlobalTheory_TypeSum_IsAvg_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_5f.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_proj
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical InnerProductSpace ComplexConjugate
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.AutomorphicL2Unitary GlobalTheory.SqIntGL
open scoped GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDisc GlobalTheory.CompanionTheory.FinDisc.Orth
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GlobalTheory.CompanionTheory.FinDisc.Orth
theorem _root_.solution (μ : Measure (GA E N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {V V' : Submodule ℂ (Sm E N)}
    (hV : IsDiscrete V) (hV' : IsDiscrete V') {x : Sm E N} (hx : x ∈ V) :
    ∃ y ∈ V', ∀ z ∈ V', ⟪l2Map μ z, l2Map μ x⟫_ℂ = ⟪l2Map μ z, l2Map μ y⟫_ℂ := by
  obtain ⟨L, hLS, hLo, hLc⟩ := GlobalTheory.T.exists_open_compact_subgroup_le E N (stabS x) (hV.aut x hx).level
  have hunit : ∀ (k : Kinf E N) {W W' : Submodule ℂ (Sm E N)}, IsDiscrete W → IsDiscrete W' → ∀ a ∈ W, ∀ b ∈ W',
      ⟪l2Map μ (cptRep E N k a), l2Map μ (cptRep E N k b)⟫_ℂ = ⟪l2Map μ a, l2Map μ b⟫_ℂ :=
    fun k _ _ h h' a ha b hb => (GlobalTheory.T.right_translate_isometry E N μ _ a b (mem_l2_of_discrete μ h ha) (mem_l2_of_discrete μ h' hb)).2
  letI : MeasurableSpace (Kinf E N) := borel _
  haveI : BorelSpace (Kinf E N) := ⟨rfl⟩
  haveI : CompactSpace (Kinf E N) := GlobalTheory.KinfCompactness.compactSpace_Kinf E N
  have key := GlobalTheory.T.representation_unitary_average (Measure.haar : Measure (Kinf E N)) (cptRep E N) (l2Map μ) (fixS V L) (fixS V' L)
    (fun g : GA E N => (LinearMap.proj g).comp (Sm E N).subtype)
    (fun k a ha b hb => hunit k hV' hV a ha.1 b hb.1)
    (fun k a ha b hb => hunit k hV' hV' a ha.1 b hb.1)
    (fun a ha => by
      obtain ⟨A, h1, h2, h3, h4, h5⟩ := GlobalTheory.T.exists_finite_dim_compact_stable E N V hV L a ha.1 ha.2
      exact ⟨A, h1, h2, fun b hb => h3 b hb, h4, h5⟩)
    (fun a ha => by
      obtain ⟨A, h1, h2, h3, h4, h5⟩ := GlobalTheory.T.exists_finite_dim_compact_stable E N V' hV' L a ha.1 ha.2
      exact ⟨A, h1, h2, fun b hb => h3 b hb, h4, h5⟩)
    (fun W hW => by
      haveI := GlobalTheory.CompanionTheory.AdmDiscFin.admissible_discrete_spaces E N L W hLo hW V' hV'
      refine Submodule.finiteDimensional_of_le (Submodule.span_mono (t := {φ | φ ∈ V' ∧ TypeB L W φ}) ?_)
      rintro a ⟨ha, hW'⟩
      exact ⟨ha.1, fun u hu g => congrFun (congrArg Subtype.val (ha.2 u hu)) g, hW'⟩)
  have hfx : ∀ u ∈ L, finRep E N u x = x := fun u hu => hLS hu
  obtain ⟨y, hy, hyz⟩ := key x ⟨hx, hfx⟩
  refine ⟨y, hy.1, fun z hz => ?_⟩
  obtain ⟨z', hz', hfix, e⟩ := GlobalTheory.T.exists_invariant_projection E N μ V' hV' L hLc z hz
  rw [e x (mem_l2_of_discrete μ hV hx) hfx, e y (mem_l2_of_discrete μ hV' hy.1) hy.2]
  exact hyz z' ⟨hz', hfix⟩
end GlobalTheory.CompanionTheory.FinDisc.Orth
