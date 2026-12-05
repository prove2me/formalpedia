-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.exists_pow_mem_range_tensorRight
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:55:02.622333+00:00
-- url     : https://prove2.me/submissions/b32243e5-2e90-484c-aecf-a9b65f148135

import Mathlib
import Definitions.hex_24.hex_55.Def_WeilConjectures_PoincareDuality_AcycLocalReduce
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.exists_pow_mem_range_tensorRight`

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

end TensorRight

section Main

variable {A : Type} [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
  [IsNoetherianRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of A[X]))

variable [hPm : (Px a).IsMaximal]

end Main

end WeilConjectures.PoincareDuality.AcycLocal
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

section Descent

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type}
  [CommRing A]
  {K : Type}
  [Field K]
  {X : Scheme.{0}}
  (f : X ⟶ Spec (.of A))
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ X)

end Descent

section Radicial

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B] {K : Type} [Field K]
  (φ : A →+* K) (K₁ : Type) [Field K₁] [Algebra K K₁]

/-- Purely inseparable extensions and tensor products -/
theorem _root_.solution [IsPurelyInseparable K K₁] (q : ℕ) [ExpChar K q]
    (z : letI := φ.toAlgebra; letI := ((algebraMap K K₁).comp φ).toAlgebra; B ⊗[A] K₁) :
    ∃ m, z ^ q ^ m ∈ (tensorRight B φ K₁).range := by
  letI := φ.toAlgebra; letI := ((algebraMap K K₁).comp φ).toAlgebra
  rcases subsingleton_or_nontrivial (B ⊗[A] K₁) with hZ | hZ
  · exact ⟨0, 0, Subsingleton.elim _ _⟩
  haveI : ExpChar (B ⊗[A] K₁) q := expChar_of_injective_ringHom
    (f := (Algebra.TensorProduct.includeRight : K₁ →ₐ[A] B ⊗[A] K₁).toRingHom.comp
      (algebraMap K K₁)) (RingHom.injective _) q
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by rw [map_zero, pow_zero, pow_one]⟩
  | tmul b k =>
    obtain ⟨m, c, hc⟩ := IsPurelyInseparable.pow_mem K q k
    exact ⟨m, (b ^ q ^ m) ⊗ₜ[A] c, by rw [tensorRight_tmul, hc, Algebra.TensorProduct.tmul_pow]⟩
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    refine ⟨m + m', ?_⟩
    rw [add_pow_expChar_pow]
    refine Subring.add_mem _ ?_ ?_
    · rw [pow_add, pow_mul]; exact pow_mem hm _
    · rw [pow_add, mul_comm, pow_mul]; exact pow_mem hm' _

end Radicial

section Origin

variable (ℓ : ℕ)
  [Fact ℓ.Prime]
  {A : Type}
  [CommRing A]
  [HenselianLocalRing A]
  [IsSepClosed (ResidueField A)]
  [IsNoetherianRing A]
  {K : Type}
  [Field K]
  [IsSepClosed K]
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))

end Origin

end WeilConjectures.PoincareDuality.AcycLocal
end

end
