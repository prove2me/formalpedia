-- Prove2me | solution 1 for GlobalTheory.NormDescent.exists_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:28:55.86312+00:00
-- url     : https://prove2.me/submissions/23f63dab-b53d-4bf9-95e3-a0b6dfcca32e

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_c8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdditivePointsDescendFieldExtension
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldTorsionPoints
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_90.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationData
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dd.hex_26.Thm_GlobalTheory_CM_EllComp_exists_isPolFibre_lift
import Theorems.hex_0c.hex_91.Thm_GlobalTheory_CM_EllComp_isPolFibre_comp
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_04.hex_c6.Thm_GlobalTheory_exists_numberField_torsion_points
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
noncomputable section
open GlobalTheory GlobalTheory.NormDescent
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.ArcPull GlobalTheory.TauTwist GlobalTheory.TorusExt
open GlobalTheory.PsiEvenPull (proj)
namespace GlobalTheory.NormDescent
theorem _root_.solution (hL : Laws) (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (P : PolAV (Sp K))
    (Q : PolAV (Sp ℂ)) (φ : Q.A.left ⟶ P.A.left) {n : ℕ} (hn : 0 < n) (h : IsPolFibre σ P Q φ) :
    ∃ (k : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ k) (i : K →+* k) (P₁ : PolAV (Sp k))
      (φ₁ : P₁.A.left ⟶ P.A.left) (Φ : Q.A.left ⟶ P₁.A.left), (algebraMap k ℂ).comp i = σ ∧ IsPolFibre i P P₁ φ₁ ∧
      IsPolFibre (algebraMap k ℂ) P₁ Q Φ ∧ Φ ≫ φ₁ = φ ∧ ∀ x : 𝟙_ (Over (Sp ℂ)) ⟶ Q.A, x ^ n = 1 →
        ∃ x₁ : 𝟙_ (Over (Sp k)) ⟶ P₁.A, x.left ≫ Φ = spMap (algebraMap k ℂ) ≫ x₁.left := by
  let k₀ : IntermediateField ℚ ℂ := σ.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ k₀ := (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finiteDimensional
  let i₀ : K →+* k₀ := σ.codRestrict k₀ fun x => ⟨x, rfl⟩
  obtain ⟨P₀, φ₀, h₀⟩ := exists_isPolFibre hL.polBaseChange i₀ P
  obtain ⟨Φ₀, e₀, H₀⟩ := CM.EllComp.exists_isPolFibre_lift (g := algebraMap k₀ ℂ) h₀ h
  obtain ⟨k, fd, le, hk⟩ := exists_numberField_torsion_points hL k₀ P₀ n hn
  let j : k₀ →+* k := (IntermediateField.inclusion le).toRingHom
  obtain ⟨P₁, φ₁, h₁⟩ := exists_isPolFibre hL.polBaseChange j P₀
  obtain ⟨Φ, e₁, H₁⟩ := CM.EllComp.exists_isPolFibre_lift (g := algebraMap k ℂ) h₁ H₀
  refine ⟨k, fd, j.comp i₀, P₁, φ₁ ≫ φ₀, Φ, rfl, CM.EllComp.isPolFibre_comp h₀ h₁, H₁,
    by rw [← Category.assoc, e₁, e₀], fun x hx => ?_⟩
  let ρ : Over.mk (spMap (algebraMap k₀ ℂ)) ⟶ Over.mk ((𝟙_ (Over (Sp ℂ))).hom ≫ spMap (algebraMap k₀ ℂ)) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.id_comp _))
  obtain ⟨y, hy, -⟩ := hk k le le_rfl (ρ ≫ pushHom H₀.2.1 (𝟙_ _) x) (by
    rw [← MonObj.comp_pow, ← map_pow, hx, map_one, MonObj.comp_one])
  have hy' : spMap (algebraMap k ℂ) ≫ y.left = x.left ≫ Φ₀ := hy.trans (Category.id_comp _)
  have w : y.left ≫ P₀.A.hom = 𝟙 (Sp k) ≫ spMap j := (Over.w y).trans (Category.id_comp _).symm
  refine ⟨Over.homMk (h₁.2.1.1.lift _ _ w) (h₁.2.1.1.lift_snd _ _ w), h₁.2.1.1.hom_ext ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans (hy'.symm.trans
      ((congrArg (_ ≫ ·) (h₁.2.1.1.lift_fst _ _ w).symm).trans (Category.assoc _ _ _).symm)))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) H₁.2.1.1.w).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (Over.w x)).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (h₁.2.1.1.lift_snd _ _ w))).symm))))
    exact (Category.id_comp _).trans (Category.comp_id _).symm
end GlobalTheory.NormDescent
