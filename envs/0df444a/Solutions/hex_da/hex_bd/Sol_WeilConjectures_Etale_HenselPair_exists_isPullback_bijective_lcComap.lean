-- Prove2me | solution 1 for WeilConjectures.Etale.HenselPair.exists_isPullback_bijective_lcComap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:39.898365+00:00
-- url     : https://prove2.me/submissions/0b5a8eca-a613-4627-bab3-ad34c80bf5b0

import Mathlib
import Definitions.hex_39.hex_c1.Def_WeilConjectures_Etale_HenselianLocallyConstantSectionsHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselPair.exists_isPullback_bijective_lcComap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u v

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Push

variable {A : Type u} [CommRing A] (I : Ideal A) (M : Ab.{u + 1})

/-- Locally constant functions on a finite scheme over a henselian pair and on its closed fibre -/
theorem _root_.solution [HenselianRing A I] {X' : Scheme.{u}}
    (π : X' ⟶ Spec (CommRingCat.of A)) [IsFinite π] (N : Type v) :
    ∃ (Z' : Scheme.{u}) (g' : Z' ⟶ X') (f' : Z' ⟶ Spec (CommRingCat.of (A ⧸ I))),
      IsPullback g' f' π (specMk I) ∧ Function.Bijective (lcComap N g') := by
  have : IsAffine X' := isAffine_of_isAffineHom π
  let ψ : CommRingCat.of A ⟶ Γ(X', ⊤) := (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ π.appTop
  let : Algebra A Γ(X', ⊤) := ψ.hom.toAlgebra
  have hψ : specAlg A Γ(X', ⊤) = Spec.map ψ := rfl
  have hπ : π = X'.isoSpec.hom ≫ specAlg A Γ(X', ⊤) := by
    rw [hψ, Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, Scheme.isoSpec_Spec_hom,
      ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  have : IsFinite (specAlg A Γ(X', ⊤)) := by
    have e : specAlg A Γ(X', ⊤) = X'.isoSpec.inv ≫ π := by
      rw [hπ, Iso.inv_hom_id_assoc]
    rw [e]
    infer_instance
  have : Module.Finite A Γ(X', ⊤) := (IsFinite.SpecMap_iff _).1 this
  refine ⟨pullback (specAlg A Γ(X', ⊤)) (specMk I),
    pullback.fst _ _ ≫ X'.isoSpec.inv, pullback.snd _ _, ?_, ?_⟩
  · refine (IsPullback.of_hasPullback (specAlg A Γ(X', ⊤)) (specMk I)).of_iso (Iso.refl _)
      X'.isoSpec.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · rw [hπ]
      simp
    · simp
  · exact bijective_lcComap_comp N (bijective_lcComap_pullback_fst N I)
      (bijective_lcComap_of_isIso N _)

end Push

end WeilConjectures.Etale.HenselPair
end

end
