-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Formal.IsoThick.exists_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:57.288994+00:00
-- url     : https://prove2.me/submissions/4cd291ad-7754-40ce-a71d-8e5de395d9bb

import Mathlib
import Definitions.hex_6d.hex_1e.Def_PositivityTheory_PublishedTheorems_TowerLemmas_FormalTowerLemmas_Imports
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_55.hex_5f.Def_PositivityTheory_PublishedTheorems_UnitKilling_UnitAnnihilation_UnitAnnihilators_ExistsUnitKillsOfIdempotent
import Definitions.hex_5c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsoOfThickenings
import Theorems.hex_9f.hex_24.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_affine_case
import Theorems.hex_6c.hex_5e.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_fibre_subsingleton
import Theorems.hex_c0.hex_23.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_isIso_restrict_thick

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Formal GlobalTheory.CompanionTheory.Formal.IsoThick
namespace GlobalTheory.CompanionTheory.Formal.IsoThick
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (X C : Over (Spec (CommRingCat.of R))) (p : C ⟶ X) [IsProper X.hom] [IsProper p.left]
    (h : ∀ e, IsIso ((Over.pullback (thick R I e)).map p).left) (x : X.left)
    (hx : I ≤ (X.hom x).asIdeal) : ∃ W : X.left.Opens, x ∈ W ∧ IsIso (p.left ∣_ W) := by
  obtain ⟨V', hV', hsub⟩ : ∃ V' : C.left.Opens, IsAffineOpen V' ∧ ∀ c, p.left c = x → c ∈ V' := by
    by_cases hc : ∃ c, p.left c = x
    · obtain ⟨c, rfl⟩ := hc
      obtain ⟨V', hV', hcV, -⟩ := exists_isAffineOpen_mem_and_subset (X := C.left) (x := c) (U := ⊤) trivial
      refine ⟨V', hV', fun c' hc' => ?_⟩
      rwa [fibre_subsingleton I X C p (h 0) c' c hc' (by rw [hc']; exact hx)]
    · exact ⟨⊥, isAffineOpen_bot _, fun c hc' => (hc ⟨c, hc'⟩).elim⟩
  have hcl : IsClosed (p.left '' (V' : Set C.left)ᶜ) :=
    p.left.isClosedMap _ V'.isOpen.isClosed_compl
  have hxO : x ∈ (p.left '' (V' : Set C.left)ᶜ)ᶜ := by
    rintro ⟨c, hc, rfl⟩
    exact hc (hsub c rfl)
  let O : X.left.Opens := ⟨_, hcl.isOpen_compl⟩
  obtain ⟨W, hW, hxW, hWO⟩ := exists_isAffineOpen_mem_and_subset (X := X.left) (x := x) (U := O) hxO
  have hle : p.left ⁻¹ᵁ W ≤ V' := by
    intro c hc
    by_contra hcV
    exact hWO hc ⟨c, hcV, rfl⟩
  haveI : IsAffine V'.toScheme := hV'
  haveI : IsAffineHom ((V'.ι ≫ p.left) ≫ X.hom) := isAffineHom_of_isAffine _
  haveI : IsAffineHom (V'.ι ≫ p.left) := IsAffineHom.of_comp _ X.hom
  have hWa : IsAffineOpen (p.left ⁻¹ᵁ W) := by
    have h1 := (hW.preimage (V'.ι ≫ p.left)).image_of_isOpenImmersion V'.ι
    have h2 : V'.ι ''ᵁ ((V'.ι ≫ p.left) ⁻¹ᵁ W) = p.left ⁻¹ᵁ W := by
      change V'.ι ''ᵁ (V'.ι ⁻¹ᵁ (p.left ⁻¹ᵁ W)) = p.left ⁻¹ᵁ W
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.2 hle
    rwa [h2] at h1
  haveI : IsAffine W.toScheme := hW
  haveI : IsAffine (p.left ⁻¹ᵁ W).toScheme := hWa
  let g : Over.mk ((p.left ⁻¹ᵁ W).ι ≫ C.hom) ⟶ Over.mk (W.ι ≫ X.hom) :=
    Over.homMk (p.left ∣_ W) (by
      change (p.left ∣_ W) ≫ W.ι ≫ X.hom = (p.left ⁻¹ᵁ W).ι ≫ C.hom
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w p])
  haveI : IsProper g.left := inferInstanceAs (IsProper (p.left ∣_ W))
  haveI : LocallyOfFiniteType (Over.mk (W.ι ≫ X.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (W.ι ≫ X.hom))
  haveI : IsAffine (Over.mk (W.ι ≫ X.hom)).left := inferInstanceAs (IsAffine W.toScheme)
  haveI : IsAffine (Over.mk ((p.left ⁻¹ᵁ W).ι ≫ C.hom)).left :=
    inferInstanceAs (IsAffine (p.left ⁻¹ᵁ W).toScheme)
  obtain ⟨s, hs, hiso⟩ := affine_case I _ _ g
    (fun e => isIso_restrict_thick (thick R I e) X C p W g rfl (h e))
    (⟨x, hxW⟩ : W.toScheme) hx
  refine ⟨W.ι ''ᵁ (W.toScheme.basicOpen s), ⟨_, hs, rfl⟩, ?_⟩
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict p.left W _)).1 hiso
end GlobalTheory.CompanionTheory.Formal.IsoThick
