-- Prove2me | solution 1 for GlobalTheory.affineOpen_inf_basicOpen_iso_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:37:31.914409+00:00
-- url     : https://prove2.me/submissions/b365d906-edd7-4e61-aa38-50e9bbdf2d92

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenInfBasicOpenIsoTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (T : Scheme.{0}) (π : T ⟶ Sp R) (B : Type) [CommRing B] [Algebra R B] (U₁ : T.Opens) (e₁ : Sp B ≅ U₁.toScheme), e₁.hom ≫ U₁.ι ≫ π = spMap (algebraMap R B) → ∀ r : R, ∃ e : Sp (Localization.Away r ⊗[R] B) ≅ (U₁ ⊓ π ⁻¹ᵁ (PrimeSpectrum.basicOpen r : (Sp R).Opens)).toScheme, e.hom ≫ (U₁ ⊓ π ⁻¹ᵁ (PrimeSpectrum.basicOpen r : (Sp R).Opens)).ι ≫ π = spMap (algebraMap R (Localization.Away r ⊗[R] B)) := by
  intro R _ T π B _ _ U₁ e₁ h r
  letI : Algebra B (Localization.Away r ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  haveI : IsLocalization.Away (algebraMap R B r) (Localization.Away r ⊗[R] B) := by
    have := IsLocalization.tensorRight (R := R) (S := B) (Localization.Away r) (Submonoid.powers r)
    simpa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] using this
  let g : Sp (Localization.Away r ⊗[R] B) ⟶ Sp B := spMap (algebraMap B (Localization.Away r ⊗[R] B))
  haveI : IsOpenImmersion g := IsOpenImmersion.of_isLocalization (algebraMap R B r)
  let f : Sp (Localization.Away r ⊗[R] B) ⟶ T := g ≫ e₁.hom ≫ U₁.ι
  have hg : Set.range g.base = (PrimeSpectrum.basicOpen (algebraMap R B r) : Set (PrimeSpectrum B)) :=
    PrimeSpectrum.localization_away_comap_range _ _
  have hr : Set.range f.base = Set.range (U₁ ⊓ π ⁻¹ᵁ (PrimeSpectrum.basicOpen r : (Sp R).Opens)).ι.base := by
    rw [Scheme.Opens.range_ι]
    have key : ∀ y : Sp B, π (U₁.ι (e₁.hom y)) ∈ (PrimeSpectrum.basicOpen r : (Sp R).Opens) ↔
        y ∈ Set.range g.base := by
      intro y
      rw [hg, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]
      rfl
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(e₁.hom (g z)).2, ?_⟩
      exact (key (g z)).2 ⟨z, rfl⟩
    · rintro ⟨hx, hx'⟩
      obtain ⟨y, hy⟩ := e₁.hom.surjective ⟨x, hx⟩
      have hy' : U₁.ι (e₁.hom y) = x := by rw [hy]; rfl
      obtain ⟨z, hz⟩ := (key y).1 (by rw [hy']; exact hx')
      refine ⟨z, ?_⟩
      rw [← hy', ← hz]; rfl
  refine ⟨IsOpenImmersion.isoOfRangeEq f _ hr, ?_⟩
  rw [IsOpenImmersion.isoOfRangeEq_hom_fac_assoc]
  simp only [f, Category.assoc, h, g]
  rw [spMap, spMap, spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact (Algebra.TensorProduct.includeRight (R := R) (A := Localization.Away r) (B := B)).comp_algebraMap
end GlobalTheory
