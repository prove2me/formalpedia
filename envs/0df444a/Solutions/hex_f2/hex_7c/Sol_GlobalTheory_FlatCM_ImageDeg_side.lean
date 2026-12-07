-- Prove2me | solution 1 for GlobalTheory.FlatCM.ImageDeg.side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:03:41.859579+00:00
-- url     : https://prove2.me/submissions/7269c5bf-bc59-4154-b2e6-9061fe3ffe80

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_ae.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmEigenLineDegreeFormula
import Definitions.hex_67.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_InjectiveOfSumEq
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermitianMetricDifferentialEqOfPairingRelation
import Definitions.hex_c0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRingStatement
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_30.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignatureStatement
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_95.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairings
import Definitions.hex_7c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsCubeLBPairingIsoBaseChange
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
import Definitions.hex_b3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegOfLatRankEqZero
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogNormEmbeddingsRingHomStatement
import Definitions.hex_0f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegISupMapRankOneLatticeOfGramStatement
import Definitions.hex_94.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeImagesEigenLinesCmUnitaryShimuraObject
import Theorems.hex_89.hex_32.Thm_GlobalTheory_FlatCM_ImageDeg_gram_images
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_8f.hex_49.Thm_GlobalTheory_CM_DegBound_eigLat_fg
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_comp
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a9.hex_76.Thm_GlobalTheory_T_deg_iSup_map_rankOne_lattice_of_gram
import Theorems.hex_26.hex_f9.Thm_GlobalTheory_T_mean_log_norm_embeddings_ringHom_eq
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
noncomputable section
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.ImageDeg
namespace GlobalTheory.FlatCM.ImageDeg
theorem _root_.solution (hU : ThetaUnifAV) (hL : Out.Laws) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {K : Type} [Field K] [NumberField K] (σ₁ : K →+* ℂ) (A B : PAT H (Sp (𝓞 K))) (FA : GenFib A.pol)
    (FB : GenFib B.pol) (hA : HermFam K (Fin FA.P₀.g → K)) (hB : HermFam K (Fin FB.P₀.g → K)) {n : ℕ}
    (f : Fin n → (A.t.G ⟶ B.t.G)) (M : Fin n → ((Fin FA.P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K)))
    (g : Matrix (Fin n) (Fin n) (𝓞 E)) (τ : 𝓞 E →+* 𝓞 K) (Ω : ℝ) (hhA : FA.IsHerm hA) (hhB : FB.IsHerm hB)
    (hf : ∀ a, IsMonHom (f a))
    (hw : ∀ a b, WeilEq B.t.PP.L (f a) (f b) A.t.PP.L (A.t.act.act (g a b)) (𝟙 _)
      (spMap (σ₁.comp (algebraMap (𝓞 K) K))))
    (hM : ∀ a, FA.IsDiffOf FB (f a) (M a)) (hr : latRank K (FA.eigLat A.t.act τ) = 1)
    (hi : ∀ a, Function.Injective (M a))
    (hind : iSupIndep (fun a => Submodule.span K
      (((FA.eigLat A.t.act τ).map ((M a).restrictScalars (𝓞 K)) : Submodule (𝓞 K) _) : Set (Fin FB.P₀.g → K))))
    (hΩ : 2 * deg hA (FA.eigLat A.t.act τ) = Ω) :
    g.det ≠ 0 ∧ deg hB (⨆ a, (FA.eigLat A.t.act τ).map ((M a).restrictScalars (𝓞 K))) =
      n * (Ω / 2) - Real.log |((Algebra.norm ℚ ((g.det : 𝓞 E) : E) : ℚ) : ℝ)| / (2 * Module.finrank ℚ E) := by
  set y : Matrix (Fin n) (Fin n) K := g.map fun x => (τ x : K) with hy
  have hgr : ∀ (s : K →+* ℂ) a b, ∀ c ∈ FA.eigLat A.t.act τ,
      hB.form s (M b c) (M a c) = s (y a b) * hA.form s c c := fun s a b c hc =>
    gram_images hU hL E H K σ₁ A B FA FB hA hB (f a) (f b) (M a) (M b) (g a b) hhA hhB (hf a) (hf b) (hw a b)
      (hM a) (hM b) τ s c hc
  obtain ⟨hne, hdeg⟩ := GlobalTheory.T.deg_iSup_map_rankOne_lattice_of_gram K _ _ hA hB n M _ y (GlobalTheory.CM.DegBound.eigLat_fg FA A.t.act τ) hr hi hind hgr
  have hdet : y.det = ((τ g.det : 𝓞 K) : K) := by
    rw [hy, show (fun x : 𝓞 E => (τ x : K)) = ⇑((algebraMap (𝓞 K) K).comp τ) from rfl, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    rfl
  refine ⟨fun h0 => hne (by rw [hdet, h0, map_zero]; rfl), ?_⟩
  have hn := GlobalTheory.T.mean_log_norm_embeddings_ringHom_eq E K τ g.det
  rw [hdeg, ← hΩ, hdet]
  have e : (∑ s : K →+* ℂ, Real.log ‖s ((τ g.det : 𝓞 K) : K)‖) / (2 * (Module.finrank ℚ K : ℝ)) =
      Real.log |((Algebra.norm ℚ ((g.det : 𝓞 E) : E) : ℚ) : ℝ)| / (2 * (Module.finrank ℚ E : ℝ)) := by
    rw [mul_comm (2 : ℝ), ← div_div, hn, div_div, mul_comm]
  rw [e]
  ring
end GlobalTheory.FlatCM.ImageDeg
