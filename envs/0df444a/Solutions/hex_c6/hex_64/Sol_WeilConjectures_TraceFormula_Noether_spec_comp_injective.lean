-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Noether.spec_comp_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:23.10332+00:00
-- url     : https://prove2.me/submissions/a731aabb-2053-4373-bf2a-8bf6e1d47969

import Mathlib
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Noether.spec_comp_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Noether

set_option backward.isDefEq.respectTransparency.types false

/-- Field-valued points are determined after a field extension -/
theorem _root_.solution {L K : Type} [Field L] [Field K] (ι : L →+* K) {X : Scheme.{0}}
    {y y' : Spec (.of L) ⟶ X}
    (h : Spec.map (CommRingCat.ofHom ι) ≫ y = Spec.map (CommRingCat.ofHom ι) ≫ y') : y = y' := by
  let 𝒰 := X.affineCover
  let pt := IsLocalRing.closedPoint L
  have hpt : y pt = y' pt := by
    have h1 := congrArg (fun g : Spec (.of K) ⟶ X ↦ g (IsLocalRing.closedPoint K)) h
    have h2 : (Spec.map (CommRingCat.ofHom ι)) (IsLocalRing.closedPoint K) = pt :=
      Subsingleton.elim _ _
    simp only [Scheme.Hom.comp_apply, h2] at h1
    exact h1
  let i := 𝒰.idx (y pt)
  have hrange : ∀ z : Spec (.of L) ⟶ X, z pt = y pt → Set.range z ⊆ Set.range (𝒰.f i) := by
    rintro z hz _ ⟨w, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint w).map z.continuous).mem_open
      (𝒰.f i).opensRange.2 (hz ▸ 𝒰.covers (y pt))
  let l := IsOpenImmersion.lift (𝒰.f i) y (hrange y rfl)
  let l' := IsOpenImmersion.lift (𝒰.f i) y' (hrange y' hpt.symm)
  have hl : l ≫ 𝒰.f i = y := IsOpenImmersion.lift_fac _ _ _
  have hl' : l' ≫ 𝒰.f i = y' := IsOpenImmersion.lift_fac _ _ _
  have hll : Spec.map (CommRingCat.ofHom ι) ≫ l = Spec.map (CommRingCat.ofHom ι) ≫ l' := by
    rw [← cancel_mono (𝒰.f i), Category.assoc, Category.assoc, hl, hl', h]
  let ψ : Γ(𝒰.X i, ⊤) ⟶ CommRingCat.of L := Spec.preimage (l ≫ (𝒰.X i).isoSpec.hom)
  let ψ' : Γ(𝒰.X i, ⊤) ⟶ CommRingCat.of L := Spec.preimage (l' ≫ (𝒰.X i).isoSpec.hom)
  have hψ : Spec.map ψ = l ≫ (𝒰.X i).isoSpec.hom := Spec.map_preimage _
  have hψ' : Spec.map ψ' = l' ≫ (𝒰.X i).isoSpec.hom := Spec.map_preimage _
  have hψι : ψ ≫ CommRingCat.ofHom ι = ψ' ≫ CommRingCat.ofHom ι := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hψ, hψ', ← Category.assoc, ← Category.assoc, hll]
  have hψψ : ψ = ψ' := by
    ext a
    exact ι.injective (congrArg (fun g : Γ(𝒰.X i, ⊤) ⟶ CommRingCat.of K ↦ g.hom a) hψι)
  have hl2 : l = l' := by
    rw [← cancel_mono (𝒰.X i).isoSpec.hom, ← hψ, ← hψ', hψψ]
  rw [← hl, ← hl', hl2]

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  (φ : K →+* K) (j : E →+* K) (hjk : ∀ a : k, j (algebraMap k E a) = algebraMap k K a)
  (hj : ∀ a, φ (j a) = j a) {X : Scheme.{0}} (c : X ⟶ Spec (.of k))

end WeilConjectures.TraceFormula.Noether
end

end
