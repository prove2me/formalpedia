-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.CMGiven.exists_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:39:40.161599+00:00
-- url     : https://prove2.me/submissions/1d85dc1b-b267-4320-8b71-51dc6b6b6b65

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_f2.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPurePeriodsSpanStatement
import Definitions.hex_7a.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodsSpanPureDecompositionStatement
import Definitions.hex_f3.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodReductionModelCmPeriodFibre
import Definitions.hex_05.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmExistsClosed
import Definitions.hex_d5.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPeriodAlgebraic
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e2.hex_14.Thm_GlobalTheory_CM_EllComp_ellMap_comp
import Theorems.hex_ed.hex_98.Thm_GlobalTheory_CM_Factor_ellMap_cancel_and_sabMap_cancel
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_comp
import Theorems.hex_af.hex_98.Thm_GlobalTheory_CM_exists_ellMap
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CM.PeriodModel GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.CMGiven
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Fl.CMGiven
theorem _root_.solution (hB : Out.PolBaseChangeSt) {M k₀ K : IntermediateField ℚ ℂ} [NumberField M] [NumberField K]
    (e₂ : M ≤ k₀) (e₅ : k₀ ≤ K) {ω : 𝓞 M} (C : Ell H (𝓞 M) ω) {ω₀ : k₀} (C₀ : Ell H k₀ ω₀)
    {φ₀ : C₀.P.A.left ⟶ C.P.A.left}
    (c₀ : EllMap C₀ C ((IntermediateField.inclusion e₂).toRingHom.comp (algebraMap (𝓞 M) M)) φ₀)
    {ω' : ℂ} (C' : Ell H ℂ ω') {φ : C'.P.A.left ⟶ C₀.P.A.left} (c' : EllMap C' C₀ (algebraMap k₀ ℂ) φ) :
    ∃ (ω₁ : 𝓞 K) (C₁ : Ell H (𝓞 K) ω₁) (φ₁ : C₁.P.A.left ⟶ C.P.A.left) (ω₂ : K) (C₂ : Ell H K ω₂)
      (φ₁₂ : C₂.P.A.left ⟶ C₁.P.A.left) (φ₂ : C₂.P.A.left ⟶ C₀.P.A.left) (φ₃ : C'.P.A.left ⟶ C₂.P.A.left),
      EllMap C₁ C (RingOfIntegers.mapRingHom (IntermediateField.inclusion (e₂.trans e₅)).toRingHom) φ₁ ∧
      EllMap C₂ C₁ (algebraMap (𝓞 K) K) φ₁₂ ∧ EllMap C₂ C₀ (IntermediateField.inclusion e₅).toRingHom φ₂ ∧
      EllMap C' C₂ (algebraMap K ℂ) φ₃ ∧ φ₃ ≫ φ₂ = φ ∧ φ₁₂ ≫ φ₁ = φ₂ ≫ φ₀ := by
  obtain ⟨C₁, φ₁, c₁⟩ := exists_ellMap hB E H _ ω C (𝓞 K)
    (RingOfIntegers.mapRingHom (IntermediateField.inclusion (e₂.trans e₅)).toRingHom)
  obtain ⟨C₂, φ₁₂, c₁₂⟩ := exists_ellMap hB E H _ _ C₁ K (algebraMap (𝓞 K) K)
  obtain ⟨φ₂, c₂, hφ₂⟩ := (Factor.ellMap_cancel_and_sabMap_cancel E H (𝓞 M) k₀ K _
    (IntermediateField.inclusion e₅).toRingHom).1 _ _ _ C C₀ C₂ φ₀ _ c₀
    ((EllComp.ellMap_comp E H _ _ C _ _ C₁ _ _ c₁).1 _ _ C₂ _ _ c₁₂)
  obtain ⟨φ₃, c₃, hφ₃⟩ := (Factor.ellMap_cancel_and_sabMap_cancel E H k₀ K ℂ _ (algebraMap K ℂ)).1
    _ _ _ C₀ C₂ C' φ₂ φ c₂ c'
  exact ⟨_, C₁, φ₁, _, C₂, φ₁₂, φ₂, φ₃, c₁, c₁₂, c₂, c₃, hφ₃, hφ₂.symm⟩
end GlobalTheory.CompanionTheory.Ar.Fl.CMGiven
