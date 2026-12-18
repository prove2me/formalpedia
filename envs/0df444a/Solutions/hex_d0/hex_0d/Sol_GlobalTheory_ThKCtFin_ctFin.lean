-- Prove2me | solution 1 for GlobalTheory.ThKCtFin.ctFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T04:42:51.782393+00:00
-- url     : https://prove2.me/submissions/163a4217-ce8d-4e5e-9ca0-9d940d754afc

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_73.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalCompactInvariantStatement
import Definitions.hex_87.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalCompactInvariantDualStatement
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueStatement
import Definitions.hex_07.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneIntegralSkewHermitianTwistStatement
import Definitions.hex_7a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneAutomorphicFunctionTwistStatement
import Definitions.hex_dd.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneTwistConstantTermStatement
import Definitions.hex_1a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbsStatement
import Definitions.hex_cf.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionRadialLogDependenceStatement
import Definitions.hex_ec.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermFundamentalDomain
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_da.hex_fd.Thm_GlobalTheory_CMImag_exists_imag_ne_zero
import Theorems.hex_84.hex_ed.Thm_GlobalTheory_CharPair_SDown_key
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_cb.hex_3e.Thm_GlobalTheory_FrameTorus_sigma_sigma
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_8c.hex_ff.Thm_GlobalTheory_T_adapted_plane_automorphic_function_twist
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_T_adapted_plane_integral_skew_hermitian_twist
import Theorems.hex_0f.hex_9b.Thm_GlobalTheory_T_adapted_plane_twist_constant_term
import Theorems.hex_62.hex_9b.Thm_GlobalTheory_T_continuous_log_hom_is_multiple_of_log_abs
import Theorems.hex_e7.hex_d9.Thm_GlobalTheory_T_exists_maximal_compact_invariant
import Theorems.hex_a6.hex_ab.Thm_GlobalTheory_T_exists_maximal_compact_invariant_dual
import Theorems.hex_c9.hex_36.Thm_GlobalTheory_T_invariant_function_radial_log_dependence
import Theorems.hex_c4.hex_36.Thm_GlobalTheory_T_levi_element_unique
import Theorems.hex_fa.hex_75.Thm_GlobalTheory_ThKCtFin_ctLevi_apply
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
noncomputable section
open GlobalTheory GlobalTheory.ThKCtFin
namespace GlobalTheory.ThKCtFin
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → (∀ Φ ∈ PolData B G.M, ∀ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure → IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ h : UA σ G.W.J, ∃ (N K : ℕ) (χ : Fin N → (AE F E)ˣ →* ℂˣ) (c : Fin N → Fin (K + 1) → ℂ), Function.Injective χ ∧ ∀ (t : (AE F E)ˣ) (m : UA σ G.W.J), IsLevi (W₁ := W₁) H' t 1 m → ∫ u in 𝓕, G.M.I om Φ (u.1 * (m * h)) ∂μ = ∑ i, ∑ k, c i k * ((χ i t : ℂˣ) : ℂ) * ((Real.log (absE F E t : ℝ) : ℝ) : ℂ) ^ (k : ℕ)) ∧ ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure → IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ h : UA σ G.W.J, ∃ (N K : ℕ) (χ : Fin N → (AE F E)ˣ →* ℂˣ) (c : Fin N → Fin (K + 1) → ℂ), Function.Injective χ ∧ ∀ (t : (AE F E)ˣ) (m : UA σ G.W.J), IsLevi (W₁ := W₁) H' t 1 m → ∫ u in 𝓕, G.M'.I om' Φ' (u.1 * (m * h)) ∂μ = ∑ i, ∑ k, c i k * ((χ i t : ℂˣ) : ℂ) * ((Real.log (absE F E t : ℝ) : ℝ) : ℂ) ^ (k : ℕ) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA
  have hcm := hT.base.cm
  have hσ : ∀ x, σ (σ x) = x := sigma_sigma hcm
  obtain ⟨c, hc, hcs⟩ := GlobalTheory.CMImag.exists_imag_ne_zero F E σ hcm
  have key : ∀ f : UA σ G.W.J → ℂ, (∃ K, IsMaxCpt σ (c • G.W.J.map σ) K ∧
      IsAut σ (c • G.W.J.map σ) K (fun x => f ((toGAd hσ G.W.J hc).symm x))) →
      ∀ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure →
      IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ h : UA σ G.W.J,
      ∃ (N K : ℕ) (χ : Fin N → (AE F E)ˣ →* ℂˣ) (cc : Fin N → Fin (K + 1) → ℂ), Function.Injective χ ∧
        ∀ (t : (AE F E)ˣ) (m : UA σ G.W.J), IsLevi (W₁ := W₁) H' t 1 m →
          ∫ u in 𝓕, f (u.1 * (m * h)) ∂μ =
            ∑ i, ∑ k, cc i k * ((χ i t : ℂˣ) : ℂ) * ((Real.log (absE F E t : ℝ) : ℝ) : ℂ) ^ (k : ℕ) := by
    intro f hf μ 𝓕 h1 h2 h3 h
    have hc1 := GlobalTheory.T.adapted_plane_integral_skew_hermitian_twist hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA hσ c hc hcs f hf μ 𝓕 h1 h2 h3 h
    have hl := GlobalTheory.T.adapted_plane_automorphic_function_twist hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA hσ c hc hcs f hf μ 𝓕 h1 h2 h3 h
    have hfd := GlobalTheory.T.adapted_plane_twist_constant_term hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA hσ c hc hcs f hf μ 𝓕 h1 h2 h3 h
    obtain ⟨N, K, χ, cc, hinj, he⟩ := GlobalTheory.T.invariant_function_radial_log_dependence F E (GlobalTheory.T.continuous_log_hom_is_multiple_of_log_abs F E) _ hc1 hl hfd
    refine ⟨N, K, χ, cc, hinj, fun t m hm => ?_⟩
    have e : leviElt σ G.W W₁ H' t = m :=
      GlobalTheory.T.levi_element_unique F E σ B _ _ _ G.W hT.geo.hW d₁ W₁ H' i₀ i₁ hA t _ _ (isLevi_leviElt ⟨m, hm⟩) hm
    rw [← he t, ctLevi_apply, e]
  exact ⟨fun Φ hΦ => key _ (GlobalTheory.T.exists_maximal_compact_invariant F E σ hσ B a a' G X om om' hKP hT c hc hcs Φ hΦ),
    fun Φ' hΦ' => key _ (GlobalTheory.T.exists_maximal_compact_invariant_dual F E σ hσ B a a' G X om om' hKP hT c hc hcs Φ' hΦ')⟩
end GlobalTheory.ThKCtFin
