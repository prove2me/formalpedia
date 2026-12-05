-- Prove2me | solution 1 for WeilConjectures.P1Proper.OShLocal.esurj0A48_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:55:01.667523+00:00
-- url     : https://prove2.me/submissions/c007dee6-4d8f-4c76-ac40-d0c09f81ae9a

import Mathlib
import Definitions.hex_d1.hex_f9.Def_WeilConjectures_P1Proper_OShLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.OShLocal.esurj0A48_of_ringEquiv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.P1Proper.OShLocal

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Etale

variable {X X' : Scheme.{u}}
  (g : X' ⟶ X)
  [AlgebraicGeometry.Etale g]
  {Ω : Type u}
  [Field Ω]
  [IsSepClosed Ω]

end Etale

section Open

variable {S : Scheme.{u}}
  {Ω : Type u}
  [Field Ω]
  [IsSepClosed Ω]
  (U : S.Opens)

variable {U}

end Open

section Transport

variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]

open FFaith in

/-- The extension property transfers along ring isomorphisms -/
theorem _root_.solution (e : A ≃+* B) (h : ESurj0A48 A) : ESurj0A48 B := by
  intro X f hf U₀ q₀ hq₀ hq₀'
  let φ : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom e.toRingHom)
  let ψ : Spec (CommRingCat.of (IsLocalRing.ResidueField B)) ⟶
      Spec (CommRingCat.of (IsLocalRing.ResidueField A)) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.mapEquiv e).toRingHom)
  have hφ : IsIso φ := by
    have : IsIso (CommRingCat.ofHom e.toRingHom) :=
      (RingEquiv.toCommRingCatIso e).isIso_hom
    infer_instance
  have hψ : IsIso ψ := by
    have : IsIso (CommRingCat.ofHom (IsLocalRing.ResidueField.mapEquiv e).toRingHom) :=
      (RingEquiv.toCommRingCatIso (IsLocalRing.ResidueField.mapEquiv e)).isIso_hom
    infer_instance
  have hsq : ικ B ≫ φ = ψ ≫ ικ A := by
    simp only [ικ, φ, ψ, ← Spec.map_comp]
    congr 1
  let f' : X ⟶ Spec (CommRingCat.of A) := f ≫ φ
  have hf' : IsProper f' := by
    have : IsProper f := hf
    infer_instance
  let Θ : fibre f ⟶ fibre f' :=
    pullback.map f (ικ B) f' (ικ A) (𝟙 X) ψ φ (by simp [f']) hsq
  have hΘ : IsIso Θ := by
    dsimp only [Θ]
    infer_instance
  have hΘι : Θ ≫ fibreι f' = fibreι f := by
    simp [Θ, fibreι]
  have : IsFinite q₀ := hq₀
  have : AlgebraicGeometry.Etale q₀ := hq₀'
  obtain ⟨U, p, hp, hp', e₀, he₀⟩ := h X f' hf' U₀ (q₀ ≫ Θ) inferInstance inferInstance
  let m : pullback p (fibreι f) ⟶ pullback p (fibreι f') :=
    pullback.map p (fibreι f) p (fibreι f') (𝟙 U) Θ (𝟙 X) (by simp) (by simp [hΘι])
  have hm : IsIso m := by
    dsimp only [m]
    infer_instance
  refine ⟨U, p, hp, hp', asIso m ≪≫ e₀, ?_⟩
  have h1 : e₀.hom ≫ q₀ = fibreMap f' p ≫ inv Θ := by
    rw [← he₀, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  change m ≫ e₀.hom ≫ q₀ = _
  rw [h1, fibreMap, fibreMap]
  simp [m]

end Transport

end WeilConjectures.P1Proper.OShLocal
end

end
