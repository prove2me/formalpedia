-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.tensorRight_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:55:04.583276+00:00
-- url     : https://prove2.me/submissions/fec365f4-19a0-48ff-893b-8d7cf5cf0c5c

import Mathlib
import Definitions.hex_24.hex_55.Def_WeilConjectures_PoincareDuality_AcycLocalReduce

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.tensorRight_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale WeilConjectures.Etale.Henselization

section Base

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Spec (.of A[X]))

end Base

section TensorRight

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B] {K : Type} [Field K]
  (φ : A →+* K) (K₁ : Type) [Field K₁] [Algebra K K₁]

lemma tensorRight_tmul (b : B) (k : K) :
    letI := φ.toAlgebra; letI := ((algebraMap K K₁).comp φ).toAlgebra
    tensorRight B φ K₁ (b ⊗ₜ[A] k) = b ⊗ₜ[A] algebraMap K K₁ k := rfl

/-- Tensoring with a field extension is injective -/
theorem _root_.solution : Function.Injective (tensorRight B φ K₁) := by
  letI := φ.toAlgebra; letI := ((algebraMap K K₁).comp φ).toAlgebra
  obtain ⟨rK, hrK⟩ := (Algebra.linearMap K K₁).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K K₁).injective)
  let rA : K₁ →ₗ[A] K :=
    { toFun := rK
      map_add' := rK.map_add
      map_smul' := fun c k ↦ by
        change rK (algebraMap K K₁ (φ c) * k) = φ c * rK k
        rw [← Algebra.smul_def, rK.map_smul, smul_eq_mul] }
  have hleft : ∀ x, LinearMap.lTensor B rA (tensorRight B φ K₁ x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul b k =>
      rw [tensorRight_tmul, LinearMap.lTensor_tmul]
      congr 1
      exact LinearMap.congr_fun hrK k
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact fun x y h ↦ (hleft x).symm.trans ((congrArg _ h).trans (hleft y))

end TensorRight

section Main

variable {A : Type} [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
  [IsNoetherianRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of A[X]))

variable [hPm : (Px a).IsMaximal]

end Main

end WeilConjectures.PoincareDuality.AcycLocal
end

end
