-- Prove2me | solution 1 for WeilConjectures.Etale.isEtaleAt_tensor_of_isEtaleAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:45.027337+00:00
-- url     : https://prove2.me/submissions/679b18b3-d29b-4825-a519-157e7c3dac1a

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isEtaleAt_tensor_of_isEtaleAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open scoped nonZeroDivisors TensorProduct

namespace WeilConjectures.Etale

/-- Étaleness at a point is stable under base change -/
theorem _root_.solution (B B₂ C₁ : Type) [CommRing B] [CommRing B₂] [CommRing C₁]
    [Algebra B B₂] [Algebra B C₁] (P : Ideal (B₂ ⊗[B] C₁)) [P.IsPrime]
    (h : Algebra.IsEtaleAt B (P.comap (Algebra.TensorProduct.includeRight (R := B) (A := B₂)
      (B := C₁)).toRingHom)) :
    Algebra.IsEtaleAt B₂ P := by
  set P₁ := P.comap (Algebra.TensorProduct.includeRight (R := B) (A := B₂) (B := C₁)).toRingHom
  haveI : Algebra.FormallyEtale B (Localization.AtPrime P₁) := h
  let Z := B₂ ⊗[B] Localization.AtPrime P₁
  haveI : Algebra.FormallyEtale B₂ Z := inferInstance
  let ψ : B₂ ⊗[B] C₁ →ₐ[B₂] Z := Algebra.TensorProduct.map (AlgHom.id B₂ B₂)
    (IsScalarTower.toAlgHom B C₁ (Localization.AtPrime P₁))
  letI : Algebra (B₂ ⊗[B] C₁) Z := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower B₂ (B₂ ⊗[B] C₁) Z := IsScalarTower.of_algebraMap_eq fun t ↦ (ψ.commutes t).symm
  haveI hZ : IsLocalization (P₁.primeCompl.map
      (Algebra.TensorProduct.includeRight (R := B) (A := B₂) (B := C₁))) Z :=
    IsLocalization.tensorProduct_tensorProduct_right B B₂ P₁.primeCompl
      (Localization.AtPrime P₁) (by ext c; rfl)
  have hdisj : Disjoint (P : Set (B₂ ⊗[B] C₁)) (P₁.primeCompl.map
      (Algebra.TensorProduct.includeRight (R := B) (A := B₂) (B := C₁))) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨c, hc, rfl⟩
    exact hc hx
  have hPp : P.IsPrime := ‹_›
  let P' : Ideal Z := P.map (algebraMap (B₂ ⊗[B] C₁) Z)
  haveI : P'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ Z P hPp hdisj.symm
  have hcomap : P'.comap (algebraMap (B₂ ⊗[B] C₁) Z) = P :=
    IsLocalization.comap_map_of_isPrime_disjoint _ Z hPp hdisj.symm
  haveI hloc' : IsLocalization.AtPrime (Localization.AtPrime P')
      (P'.comap (algebraMap (B₂ ⊗[B] C₁) Z)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (P₁.primeCompl.map (Algebra.TensorProduct.includeRight (R := B) (A := B₂) (B := C₁)))
      (Localization.AtPrime P') P'
  have hM : (P'.comap (algebraMap (B₂ ⊗[B] C₁) Z)).primeCompl = P.primeCompl := by
    ext x
    simp only [Ideal.mem_primeCompl_iff, hcomap]
  haveI : IsLocalization.AtPrime (Localization.AtPrime P') P := by
    unfold IsLocalization.AtPrime
    rw [← hM]
    exact hloc'
  haveI : Algebra.FormallyEtale Z (Localization.AtPrime P') :=
    Algebra.FormallyEtale.of_isLocalization P'.primeCompl
  haveI : Algebra.FormallyEtale B₂ (Localization.AtPrime P') := Algebra.FormallyEtale.comp B₂ Z _
  let e : Localization.AtPrime P' ≃ₐ[B₂ ⊗[B] C₁] Localization.AtPrime P :=
    IsLocalization.algEquiv P.primeCompl _ _
  exact Algebra.FormallyEtale.of_equiv (A := Localization.AtPrime P') (e.restrictScalars B₂)

end WeilConjectures.Etale
end

end
