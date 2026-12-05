-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.Normalization.indEtale_osh
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:38.795653+00:00
-- url     : https://prove2.me/submissions/29cb856c-5efb-4b09-ba4d-405140d4259b

import Mathlib
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
import Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.Normalization.indEtale_osh`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeilConjectures.Etale
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.Normalization

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Core

open Polynomial TensorProduct

variable {C D : Type} [CommRing C] [IsDomain C] [CommRing D] [Algebra C D]
  (q : Ideal D) [q.IsPrime]

variable (R : Type) [CommRing R] [Algebra C R] [Algebra.Etale C R]

end Core

attribute [instance] IndEtaleQuot.ringC IndEtaleQuot.domC IndEtaleQuot.ringD IndEtaleQuot.algD
  IndEtaleQuot.noeth IndEtaleQuot.prime

/-- The strict henselization of a variety is ind-étale over a finite type algebra -/
theorem _root_.solution {S₀ : Scheme.{0}} {k : Type} [Field k] (σ : S₀ ⟶ Spec (.of k))
    [LocallyOfFiniteType σ] {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S₀)
    {A : Type} [CommRing A] (e : OSh s ≃+* A) :
    ∃ (R₀ : Type) (_ : CommRing R₀) (_ : Algebra k R₀) (_ : Algebra.FiniteType k R₀)
      (_ : Algebra R₀ A), IndEtale R₀ A := by
  classical
  let N₁ : Nbhd s := ⟨Scheme.Etale.mk (𝟙 S₀), Over.homMk s (Category.comp_id s)⟩
  obtain ⟨R₀, g₀, hg₀, ψ₀, h₀, -⟩ := exists_specNbhd s N₁
  let κk : CommRingCat.of k ⟶ R₀ := Spec.preimage (g₀ ≫ σ)
  have hft : κk.hom.FiniteType := by
    have : LocallyOfFiniteType (Spec.map κk) := by rw [Spec.map_preimage]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  letI : Algebra k R₀ := κk.hom.toAlgebra
  haveI : Algebra.FiniteType k R₀ := hft
  let φ₀ : R₀ →+* A := e.toRingHom.comp (ιR s R₀ g₀ ψ₀ h₀).hom
  letI : Algebra R₀ A := φ₀.toAlgebra
  refine ⟨R₀, inferInstance, inferInstance, inferInstance, inferInstance, fun T ↦ ?_⟩
  obtain ⟨R', g', hg', ψ', h', b₀, hT⟩ := exists_common_stage s R₀ g₀ ψ₀ h₀ (T.image e.symm)
  let τ : R₀ ⟶ R' := Spec.preimage b₀.1.left
  have hw : b₀.1.left ≫ g₀ = g' := MorphismProperty.Over.w b₀.1
  have hτet : Etale (Spec.map τ) := by
    change Etale (Spec.map (Spec.preimage b₀.1.left))
    rw [Spec.map_preimage]
    haveI : Etale (b₀.1.left ≫ g₀) := by rw [hw]; infer_instance
    exact Etale.of_comp b₀.1.left g₀
  letI : Algebra R₀ R' := τ.hom.toAlgebra
  haveI : Algebra.Etale R₀ R' := (HasRingHomProperty.Spec_iff (P := @Etale)).mp hτet
  have hcomp : ∀ r : R₀, (ιR s R' g' ψ' h') (τ r) = ιR s R₀ g₀ ψ₀ h₀ r := fun r ↦
    congrArg (fun φ ↦ (CommRingCat.Hom.hom φ) r) (ιR_comp_preimage s b₀)
  let gR : R' →ₐ[R₀] A :=
    { toRingHom := e.toRingHom.comp (ιR s R' g' ψ' h').hom
      commutes' := fun r ↦ by
        change e ((ιR s R' g' ψ' h') (τ r)) = _
        rw [hcomp]
        rfl }
  refine ⟨R', inferInstance, inferInstance, inferInstance, gR, fun x hx ↦ ?_⟩
  obtain ⟨r, hr⟩ := hT (e.symm x) (Finset.mem_image_of_mem _ hx)
  refine ⟨r, ?_⟩
  change e ((ιR s R' g' ψ' h') r) = x
  rw [hr, RingEquiv.apply_symm_apply]

end WeilConjectures.PoincareDuality.Normalization
end

end
