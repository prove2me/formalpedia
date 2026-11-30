-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.LocModel.exists_toSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:33:34.649863+00:00
-- url     : https://prove2.me/submissions/dabf7e82-cf29-4dc5-abb9-dee40c8acc45

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_f4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModel
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_7a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperPullbackLineBundle
import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
import Theorems.hex_3d.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RegSection_existsUnique_section
import Theorems.hex_bc.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RegSection_section_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LocModel
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.LocModel
theorem _root_.solution [IsLocallyNoetherian X] (hall : ∀ q : X, genPt ξ ⤳ q) (hG : IsCptGen ξ) {R : Type} [CommRing R]
    (f : R →+* Ω) (hreg : ∀ (a : R) (q : Cpt ξ), f a ∈ regAt ξ q) :
    ∃ t : X ⟶ Spec (CommRingCat.of R), ξ ≫ t = Spec.map (CommRingCat.ofHom f) ∧
      ∀ (p : Cpt ξ) (ρ : R →+* X.presheaf.stalk p.1), (∀ a, genMap ξ p (ρ a) = f a) →
        X.fromSpecStalk p.1 ≫ t = Spec.map (CommRingCat.ofHom ρ : CommRingCat.of R ⟶ X.presheaf.stalk p.1) := by
  let ev : Γ(X, ⊤) →+* Ω := (X.presheaf.germ ⊤ (genPt ξ) trivial ≫ CoordExtend.gpC ξ).hom
  have hev' : ∀ (r : X) (hr : genPt ξ ⤳ r) (hrU : r ∈ (⊤ : X.Opens)) (g : Γ(X, ⊤)),
      genMap ξ ⟨r, hr⟩ ((X.presheaf.germ ⊤ r hrU).hom g) = ev g := by
    intro r hr hrU g
    change (X.presheaf.germ ⊤ r hrU ≫ X.presheaf.stalkSpecializes hr ≫ CoordExtend.gpC ξ).hom g = _
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
  have hev : ∀ (q : Cpt ξ) (g : Γ(X, ⊤)), genMap ξ q ((X.presheaf.germ ⊤ q.1 trivial).hom g) = ev g :=
    fun q g => hev' q.1 q.2 trivial g
  have hinj : Function.Injective ev := fun a b h =>
    RegSection.section_eq hG ⊤ (fun q _ => hall q) a b fun q _ =>
      (hev ⟨q, hall q⟩ a).trans (h.trans (hev ⟨q, hall q⟩ b).symm)
  have hsec : ∀ a : R, ∃ g : Γ(X, ⊤), ev g = f a := by
    intro a
    obtain ⟨g, hg, -⟩ := RegSection.existsUnique_section X Ω ξ hG ⊤ (fun q _ => hall q) (f a)
      ⟨genPt ξ, trivial⟩ (fun q _ => hreg a ⟨q, hall q⟩)
    exact ⟨g, (hev ⟨genPt ξ, hall _⟩ g).symm.trans (hg _ trivial)⟩
  choose φ' hφ' using hsec
  let φ : R →+* Γ(X, ⊤) :=
    { toFun := φ'
      map_one' := hinj (by rw [hφ', map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hφ', map_mul, map_mul, hφ', hφ'])
      map_zero' := hinj (by rw [hφ', map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hφ', map_add, map_add, hφ', hφ']) }
  refine ⟨X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ), ?_, fun p ρ hρ => ?_⟩
  · have h0 : Spec.map (CoordExtend.gpC ξ) ≫ X.fromSpecStalk (genPt ξ) = ξ :=
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ
    have h1 : ξ ≫ X.toSpecΓ = Spec.map (X.presheaf.germ ⊤ (genPt ξ) trivial ≫ CoordExtend.gpC ξ) := by
      rw [Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ, ← Category.assoc, h0]
    rw [← Category.assoc, h1, ← Spec.map_comp]
    congr 1
    ext a
    exact hφ' a
  · rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp]
    congr 1
    ext a
    apply hG.inj p
    refine (hev p (φ' a)).trans ((hφ' a).trans (hρ a).symm)
end GlobalTheory.CompanionTheory.Ar.Flat.LocModel
