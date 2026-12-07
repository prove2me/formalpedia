-- Prove2me | solution 1 for GlobalTheory.Vert.Model.topologicalKrullDim_genFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:00:16.73048+00:00
-- url     : https://prove2.me/submissions/3f32d533-1ed6-47fe-b1cd-883b98dc78ef

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_8d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimGen
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_25.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartTrdegEqRelDim
import Theorems.hex_9a.hex_83.Thm_GlobalTheory_Vert_Model_map_bot_eq_genericPoint
import Theorems.hex_f5.hex_81.Thm_GlobalTheory_Vert_Model_exists_chart_trdeg_eq_relDim
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_44.hex_c9.Thm_GlobalTheory_ProjVar_CxExt_map_injective
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_75.hex_16.Thm_GlobalTheory_QCoh_topologicalKrullDim_mono
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_5a.hex_37.Thm_GlobalTheory_Vert_Model_Hom_relDim_add
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.VB
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model
open TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
namespace GlobalTheory.Vert.Model
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (Z Z₁ : Model O) (f : Hom Z₁ Z),
    topologicalKrullDim f.genFibre = f.relDim := by
  intro O _ _ _ Z Z₁ f
  refine f.dim_genFibre_le.antisymm ?_
  have hη : f.f (genericPoint Z₁.X) = genericPoint Z.X := by
    have := (genericPoint_spec Z₁.X).image f.f.continuous
    rw [Set.image_univ, f.f.surjective.range_eq, closure_univ] at this
    exact this.eq (genericPoint_spec Z.X)
  obtain ⟨A, _, _, _, _, _, j, _, -, hj, hA⟩ :=
    exists_chart_trdeg_eq_relDim Z Set.univ isOpen_univ trivial
  obtain ⟨B, _, _, _, _, _, j₁, _, hr, hj₁, hB⟩ :=
    exists_chart_trdeg_eq_relDim Z₁ (f.f ⁻¹' Set.range j)
      (j.isOpenEmbedding.isOpen_range.preimage f.f.continuous)
      ⟨_, (map_bot_eq_genericPoint j).trans hη.symm⟩
  have hr' : Set.range (j₁ ≫ f.f) ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact hr ⟨x, rfl⟩
  let ψ := Spec.preimage (IsOpenImmersion.lift j (j₁ ≫ f.f) hr')
  have hψ : Spec.map ψ ≫ j = j₁ ≫ f.f := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  let : Algebra A B := ψ.hom.toAlgebra
  have hpt (p : PrimeSpectrum B) : f.f (j₁ p) = j (PrimeSpectrum.comap (algebraMap A B) p) :=
    congr($hψ p).symm
  have hc : CommRingCat.ofHom (algebraMap O A) ≫ ψ = CommRingCat.ofHom (algebraMap O B) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hj, ← hj₁, ← Category.assoc, hψ, Category.assoc, f.comp_str]
  have : IsScalarTower O A B := IsScalarTower.of_algebraMap_eq fun a => congr($(hc).hom a).symm
  have : Algebra.FiniteType A B := .of_restrictScalars_finiteType O A B
  have : FaithfulSMul A B := by
    have h := hpt ⟨⊥, inferInstance⟩
    rw [map_bot_eq_genericPoint, hη, ← map_bot_eq_genericPoint j] at h
    rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot]
    exact (congrArg PrimeSpectrum.asIdeal (j.isOpenEmbedding.injective h)).symm
  obtain ⟨e, he⟩ := exists_trdeg_eq_natCast A (A := B)
  have hadd := trdeg_add_eq O A (A := B)
  rw [hA, hB, he] at hadd
  obtain rfl : e = f.relDim := by
    have h₁ : Z.relDim + e = Z₁.relDim := by exact_mod_cast hadd
    have h₂ := f.relDim_add
    omega
  have := IsLocalization.tensorRight (S := B) (FractionRing A) (nonZeroDivisors A)
  have hemb := j₁.isOpenEmbedding.isEmbedding.comp
      (PrimeSpectrum.localization_comap_isEmbedding (FractionRing A ⊗[A] B)
        (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)))
  rw [← ringKrullDim_genericFibre_eq A (FractionRing A) he,
    ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ← topologicalKrullDim_eq_of_isEmbedding hemb rfl]
  refine (QCoh.topologicalKrullDim_mono ?_).trans (topologicalKrullDim_eq_of_isEmbedding
    (f.f.fiberι (genericPoint Z.X)).isEmbedding (f.f.range_fiberι _)).le
  rintro _ ⟨p, rfl⟩
  have hp := (PrimeSpectrum.localization_comap_range (FractionRing A ⊗[A] B)
    (Algebra.algebraMapSubmonoid B (nonZeroDivisors A))).le ⟨p, rfl⟩
  refine (hpt _).trans ((congrArg j (PrimeSpectrum.ext (eq_bot_iff.2 fun a ha => ?_))).trans
    (map_bot_eq_genericPoint j))
  by_contra h0
  exact Set.disjoint_left.1 hp ⟨a, mem_nonZeroDivisors_of_ne_zero h0, rfl⟩ ha
end GlobalTheory.Vert.Model
