-- Prove2me | solution 1 for GlobalTheory.hom_deriv_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:21.154994+00:00
-- url     : https://prove2.me/submissions/795947e1-ac28-4db6-9cf4-53941aa193ad

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_b8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivBaseChange
import Theorems.hex_51.hex_6f.Thm_GlobalTheory_PolFibre_cancel
import Theorems.hex_f3.hex_a6.Thm_GlobalTheory_PolFibre_vec_iff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_8e.hex_eb.Thm_GlobalTheory_UU_isMonHom_of_over_isMonHom
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_lieComb_baseChange
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] (P Q : Out.PolAV (Sp R)) (v : epsR R ⟶ P.A) (t : epsR R ⟶ Q.A) (R₀ : Type) [CommRing R₀] (ρ : R →+* R₀) (P₀ Q₀ : Out.PolAV (Sp R₀)) (φ : P₀.A.left ⟶ P.A.left) (ψ : Q₀.A.left ⟶ Q.A.left) (v₀ : epsR R₀ ⟶ P₀.A) (t₀ : epsR R₀ ⟶ Q₀.A) (f : P₀.A ⟶ Q₀.A) (a : R₀), IsPolFibre ρ P P₀ φ → IsPolFibre ρ Q Q₀ ψ → IsVecOver ρ φ v v₀ → IsVecOver ρ ψ t t₀ → IsMonHom f → IsLieComb ![a] ![t₀] (v₀ ≫ f) → ∀ (R₁ : Type) [CommRing R₁] (g : R₀ →+* R₁), (∀ (P₁ Q₁ : Out.PolAV (Sp R₁)) (φ₁ : P₁.A.left ⟶ P.A.left) (ψ₁ : Q₁.A.left ⟶ Q.A.left) (v₁ : epsR R₁ ⟶ P₁.A) (t₁ : epsR R₁ ⟶ Q₁.A), IsPolFibre (g.comp ρ) P P₁ φ₁ → IsPolFibre (g.comp ρ) Q Q₁ ψ₁ → IsVecOver (g.comp ρ) φ₁ v v₁ → IsVecOver (g.comp ρ) ψ₁ t t₁ → ∃ f₁ : P₁.A ⟶ Q₁.A, IsMonHom f₁ ∧ IsLieComb ![g a] ![t₁] (v₁ ≫ f₁)) := by
  intro R _ P Q v t R₀ _ ρ P₀ Q₀ φ ψ v₀ t₀ f a hP hQ hv ht hf hlie R₁ _ g P₁ Q₁ φ₁ ψ₁ v₁ t₁ hP₁ hQ₁ hv₁ ht₁

  obtain ⟨φ', hφ', hφφ⟩ := PolFibre.cancel hP hP₁
  obtain ⟨ψ', hψ', hψψ⟩ := PolFibre.cancel hQ hQ₁
  have hv' : IsVecOver g φ' v₀ v₁ :=
    (PolFibre.vec_iff hP.2.1.1 hφ'.2.1.1.w hv).mpr (by rw [hφφ]; exact hv₁)
  have ht' : IsVecOver g ψ' t₀ t₁ :=
    (PolFibre.vec_iff hQ.2.1.1 hψ'.2.1.1.w ht).mpr (by rw [hψψ]; exact ht₁)

  have hsq : (φ' ≫ f.left) ≫ Q₀.A.hom = P₁.A.hom ≫ spMap g := by
    rw [Category.assoc, Over.w f]
    exact hφ'.2.1.1.w
  let f₁ : P₁.A ⟶ Q₁.A :=
    Over.homMk (hψ'.2.1.1.lift (φ' ≫ f.left) P₁.A.hom hsq) (hψ'.2.1.1.lift_snd _ _ _)
  have hf₁ : f₁.left ≫ ψ' = φ' ≫ f.left := hψ'.2.1.1.lift_fst _ _ _
  have : IsMonHom f := hf
  refine ⟨f₁, GlobalTheory.UU.isMonHom_of_over_isMonHom hφ'.2.1 hψ'.2.1 f f₁ hf₁, ?_⟩

  have hw : (v₁ ≫ f₁).left ≫ ψ' = spMap (Chart.dualMapR g) ≫ (v₀ ≫ f).left := by
    have e : v₁.left ≫ φ' = spMap (Chart.dualMapR g) ≫ v₀.left := hv'
    simp only [Over.comp_left, Category.assoc, hf₁]
    rw [← Category.assoc, e, Category.assoc]
  have key := (lieComb_baseChange R₀ R₁ g Q₀.A Q₁.A ψ' hψ'.2.1 1 ![t₀] (v₀ ≫ f) ![a] ![t₁] (v₁ ≫ f₁)
    (by intro j; fin_cases j; exact ht') hlie).mp hw
  convert key using 1
  funext i
  fin_cases i
  rfl
end GlobalTheory
