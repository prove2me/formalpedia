-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.LowDict.dict_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:17:26.129259+00:00
-- url     : https://prove2.me/submissions/01bba627-f7df-49b8-8db5-fa44b06e8272

import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_95.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeCocyclesLiftToNerve
import Theorems.hex_a8.hex_dc.Thm_GlobalTheory_CompanionTheory_HopfC_LowDict_exists_quot_equiv
import Theorems.hex_40.hex_04.Thm_GlobalTheory_CompanionTheory_HopfC_LowDict_Z2_eq_ker
import Theorems.hex_5b.hex_67.Thm_GlobalTheory_CatCoh_commAlgFunctorCocyclesOne_eq_ker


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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.LowDict
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CompanionTheory.HopfC.LowDict
theorem _root_.solution : DictSt → ∀ {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R),
    ∃ (u₁ : H1 F ≃ₗ[R] HH F 1) (u₂ : H2 F ≃ₗ[R] HH F 2), IsIdealValuedLiftSystemCocycle F u₁.toLinearMap ∧ IsDegreeTwoComparison F u₂.toLinearMap ∧
      (∀ f : Z1 F, ∃ x : Zc F 1, ∀ (T T' : C) (φ : T ⟶ T'), x.1 (ComposableArrows.mk₁ φ) = f.1 T T' φ) ∧
      (∀ f : Z2 F, ∃ x : Zc F 2, ∀ (T T' T'' : C) (φ : T ⟶ T') (ψ : T' ⟶ T''),
        x.1 (ComposableArrows.mk₂ φ ψ) = f.1 T T' T'' φ ψ) := by
  intro hD R _ C _ F
  obtain ⟨e₀, e₁, e₂, e₃, v₀, v₁, v₂, -, h₀, h₁, h₂⟩ := hD R C F
  have k₁ : ∀ x, x ∈ Zc F 1 ↔ e₁ x ∈ Z1 F := fun x ↦ by
    rw [commAlgFunctorCocyclesOne_eq_ker, LinearMap.mem_ker, LinearMap.mem_ker, ← h₁, LinearEquiv.map_eq_zero_iff]
  have k₂ : ∀ x, x ∈ Zc F 2 ↔ e₂ x ∈ Z2 F := fun x ↦ by
    rw [Z2_eq_ker, LinearMap.mem_ker, LinearMap.mem_ker, ← h₂, LinearEquiv.map_eq_zero_iff]
  have b₁ : ∀ (x : Zc F 1) (f : Z1 F), e₁ x.1 = f.1 →
      (x ∈ BZ F 1 ↔ f ∈ LinearMap.range ((d0 F).codRestrict (Z1 F) (commAlgFunctorCoboundaryZero_mem_cocyclesOne F))) := fun x f hxf ↦ by
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨e₀ g, Subtype.ext ?_⟩
      rw [LinearMap.codRestrict_apply, ← h₀, hg]
      exact hxf
    · rintro ⟨g, hg⟩
      refine ⟨e₀.symm g, e₁.injective ?_⟩
      rw [h₀, LinearEquiv.apply_symm_apply]
      exact (congrArg Subtype.val hg).trans hxf.symm
  have b₂ : ∀ (x : Zc F 2) (f : Z2 F), e₂ x.1 = f.1 →
      (x ∈ BZ F 2 ↔ f ∈ LinearMap.range ((d1 F).codRestrict (Z2 F) (differential_one_mem_scaled_lattice F))) := fun x f hxf ↦ by
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨e₁ g, Subtype.ext ?_⟩
      rw [LinearMap.codRestrict_apply, ← h₁, hg]
      exact hxf
    · rintro ⟨g, hg⟩
      refine ⟨e₁.symm g, e₂.injective ?_⟩
      rw [h₁, LinearEquiv.apply_symm_apply]
      exact (congrArg Subtype.val hg).trans hxf.symm
  obtain ⟨u₁, c₁, s₁⟩ := exists_quot_equiv e₁ (Zc F 1) (Z1 F) k₁ (BZ F 1) _ b₁
  obtain ⟨u₂, c₂, s₂⟩ := exists_quot_equiv e₂ (Zc F 2) (Z2 F) k₂ (BZ F 2) _ b₂
  refine ⟨u₁, u₂, fun f x hx ↦ c₁ f x ?_, fun f x hx ↦ c₂ f x ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · funext T T' φ
    exact (v₁ x.1 T T' φ).trans (hx T T' φ)
  · funext T T' T'' φ ψ
    exact (v₂ x.1 T T' T'' φ ψ).trans (hx T T' T'' φ ψ)
  · obtain ⟨x, hx⟩ := s₁ f
    exact ⟨x, fun T T' φ ↦ (v₁ x.1 T T' φ).symm.trans (congrFun (congrFun (congrFun hx T) T') φ)⟩
  · obtain ⟨x, hx⟩ := s₂ f
    exact ⟨x, fun T T' T'' φ ψ ↦ (v₂ x.1 T T' T'' φ ψ).symm.trans
      (congrFun (congrFun (congrFun (congrFun (congrFun hx T) T') T'') φ) ψ)⟩
end GlobalTheory.CompanionTheory.HopfC.LowDict
