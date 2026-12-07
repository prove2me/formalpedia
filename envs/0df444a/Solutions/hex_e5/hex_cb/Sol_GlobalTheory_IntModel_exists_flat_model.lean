-- Prove2me | solution 1 for GlobalTheory.IntModel.exists_flat_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:40:52.559482+00:00
-- url     : https://prove2.me/submissions/bcd69d7f-98dd-4b27-bcd8-7f9a51bd271b

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_7b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EventuallySectionAndRelAmplePowDiv
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_c6.hex_e7.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_AlgStep
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4f.hex_41.Thm_GlobalTheory_CommonModel_exists_common
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_85.hex_3c.Thm_GlobalTheory_ProjClosure_exists_isProjOver_isPullback_of_isLocalization
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_ed.hex_3b.Thm_GlobalTheory_ProjSpace_isProjOver_comp_of_isClosedImmersion
import Theorems.hex_8f.hex_d9.Thm_GlobalTheory_mono_specMap_localization
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CechPic
open scoped TensorProduct
open GlobalTheory GlobalTheory.IntModel
namespace GlobalTheory.IntModel
theorem _root_.solution {O K : Type} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    {Y : Scheme.{0}} [IsIntegral Y] (q : Y ⟶ Sp K) (hq : IsProjOver q) {ι : Type} [Fintype ι]
    (P : ι → Scheme.{0}) (p : ∀ i, P i ⟶ Sp O) (f : ∀ i, Y ⟶ P i) (hp : ∀ i, IsProjOver (p i))
    (hf : ∀ i, f i ≫ p i = q ≫ spMap (algebraMap O K)) :
    ∃ (X : Scheme.{0}) (π : X ⟶ Sp O) (j : Y ⟶ X), IsIntegral X ∧ IsProjOver π ∧ Flat π ∧
      IsPullback j q π (spMap (algebraMap O K)) ∧ ∀ i, ∃ g : X ⟶ P i, j ≫ g = f i ∧ g ≫ p i = π := by
  obtain ⟨W₀, s₀, i₀, hs₀, H₀⟩ :=
    GlobalTheory.ProjClosure.exists_isProjOver_isPullback_of_isLocalization (nonZeroDivisors O) q hq
  obtain ⟨W, h, r, hW, hr, hg⟩ :=
    CommonModel.exists_common s₀ hs₀ i₀ P p f hp (fun i => (hf i).trans H₀.w.symm) Finset.univ
  have w : h ≫ r ≫ s₀ = q ≫ spMap (algebraMap O K) := by rw [← Category.assoc, hr, H₀.w]
  have hqp : IsProper q := CommonModel.isProper_of_isProjOver hq
  have hsp : IsProper (r ≫ s₀) := CommonModel.isProper_of_isProjOver hW
  have hb := IsPullback.of_hasPullback (r ≫ s₀) (spMap (algebraMap O K))
  let f' : Y ⟶ pullback (r ≫ s₀) (spMap (algebraMap O K)) := pullback.lift h q w
  have hf' : f' ≫ pullback.snd _ _ = q := pullback.lift_snd _ _ _
  let ρ : pullback (r ≫ s₀) (spMap (algebraMap O K)) ⟶ Y :=
    H₀.lift (pullback.fst _ _ ≫ r) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
  have hρ : ρ ≫ q = pullback.snd _ _ := H₀.lift_snd _ _ _
  have hfρ : f' ≫ ρ = 𝟙 Y := by
    apply H₀.hom_ext
    · rw [Category.assoc, H₀.lift_fst, pullback.lift_fst_assoc, hr, Category.id_comp]
    · rw [Category.assoc, hρ, pullback.lift_snd, Category.id_comp]
  have : IsSeparated (ρ ≫ q) := by rw [hρ]; infer_instance
  have : IsSeparated ρ := IsSeparated.of_comp ρ q
  have : IsClosedImmersion (f' ≫ ρ) := by rw [hfρ]; infer_instance
  have : IsClosedImmersion f' := IsClosedImmersion.of_comp f' ρ
  have hh : f' ≫ pullback.fst _ _ = h := pullback.lift_fst _ _ _
  have : IsAffineHom (pullback.fst (r ≫ s₀) (spMap (algebraMap O K))) :=
    MorphismProperty.of_isPullback hb.flip (isAffineHom_of_isAffine _)
  have : QuasiCompact h := by rw [← hh]; infer_instance
  have : Flat (spMap (algebraMap O K)) := flat_specMap_localization (nonZeroDivisors O) K
  have : Mono (spMap (algebraMap O K)) := mono_specMap_localization (nonZeroDivisors O) K
  have hpb := isPullback_toImage_of_isClosedImmersion h f' _ hh
  refine ⟨h.image, h.imageι ≫ r ≫ s₀, h.toImage, inferInstance,
    ProjSpace.isProjOver_comp_of_isClosedImmersion _ hW, flat_image_of_over_fractionField h (r ≫ s₀) q w.symm, ?_,
    fun i => ?_⟩
  · have := hpb.flip.paste_vert hb
    rwa [hf'] at this
  · obtain ⟨g, h₁, h₂⟩ := hg i (Finset.mem_univ i)
    exact ⟨h.imageι ≫ g, by rw [← Category.assoc, h.toImage_imageι, h₁], by rw [Category.assoc, h₂]⟩
end GlobalTheory.IntModel
