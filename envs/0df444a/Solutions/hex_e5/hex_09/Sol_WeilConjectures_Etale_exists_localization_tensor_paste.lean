-- Prove2me | solution 1 for WeilConjectures.Etale.exists_localization_tensor_paste
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:18.553142+00:00
-- url     : https://prove2.me/submissions/3a96587c-a55f-44ef-a368-5606ebce9463

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_localization_tensor_paste`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.Etale

/-- Pasting a localization with an étale base change -/
theorem _root_.solution (A H O R A₂ O₂ B R₁ : Type) [CommRing A] [CommRing H]
    [CommRing O] [CommRing R] [CommRing A₂] [CommRing O₂] [CommRing B] [CommRing R₁]
    [Algebra A H] [Algebra A O] [Algebra H R] [Algebra O R] [Algebra A R] [IsScalarTower A H R]
    [IsScalarTower A O R] (M : Submonoid A) [IsLocalization (M.map (algebraMap A H)) R]
    [Algebra A A₂] [Algebra A₂ O₂] [Algebra A O₂] [Algebra O O₂] [IsScalarTower A A₂ O₂]
    [IsScalarTower A O O₂] [Algebra.IsPushout A O A₂ O₂]
    [Algebra O B] [Algebra B R₁] [Algebra O R₁] [Algebra R R₁] [IsScalarTower O B R₁]
    [IsScalarTower O R R₁] [Algebra.IsPushout O B R R₁]
    [Algebra B O₂] [IsScalarTower O B O₂] [Algebra.Etale B O₂] :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra (H ⊗[A] A₂) T) (_ : Algebra H T)
      (_ : IsScalarTower H (H ⊗[A] A₂) T) (_ : Algebra R T) (_ : IsScalarTower H R T)
      (_ : Algebra R₁ T) (_ : IsScalarTower R R₁ T),
      IsLocalization ((M.map (algebraMap A H)).map (algebraMap H (H ⊗[A] A₂))) T ∧
        Algebra.Etale R₁ T := by
  let T := R₁ ⊗[B] O₂
  letI : Algebra O₂ T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra H T := ((algebraMap R T).comp (algebraMap H R)).toAlgebra
  letI : Algebra A T := ((algebraMap H T).comp (algebraMap A H)).toAlgebra
  letI : Algebra A₂ T := ((algebraMap O₂ T).comp (algebraMap A₂ O₂)).toAlgebra
  haveI : IsScalarTower R R₁ T := inferInstance
  haveI : IsScalarTower H R T := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower A H T := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower A₂ O₂ T := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower O R₁ T := inferInstance
  haveI : IsScalarTower O R T := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply O R₁ T, IsScalarTower.algebraMap_apply O R R₁,
      ← IsScalarTower.algebraMap_apply R R₁ T]
  have hBT : ∀ b : B, algebraMap B T b = algebraMap O₂ T (algebraMap B O₂ b) := fun b ↦ by
    change algebraMap B R₁ b ⊗ₜ[B] (1 : O₂) = (1 : R₁) ⊗ₜ[B] algebraMap B O₂ b
    rw [Algebra.algebraMap_eq_smul_one (A := R₁), Algebra.algebraMap_eq_smul_one (A := O₂),
      TensorProduct.smul_tmul]
  haveI : IsScalarTower B O₂ T := IsScalarTower.of_algebraMap_eq hBT
  haveI : IsScalarTower B R₁ T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower O O₂ T := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply O R₁ T, IsScalarTower.algebraMap_apply O B R₁,
      ← IsScalarTower.algebraMap_apply B R₁ T, hBT, ← IsScalarTower.algebraMap_apply O B O₂]
  haveI : IsScalarTower A R T := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A H T, IsScalarTower.algebraMap_apply H R T,
      ← IsScalarTower.algebraMap_apply A H R]
  haveI : IsScalarTower A O T := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A R T, IsScalarTower.algebraMap_apply A O R,
      ← IsScalarTower.algebraMap_apply O R T]
  haveI : IsScalarTower A O₂ T := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A O T, IsScalarTower.algebraMap_apply A O O₂,
      ← IsScalarTower.algebraMap_apply O O₂ T]
  haveI : IsScalarTower A A₂ T := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A O₂ T, IsScalarTower.algebraMap_apply A A₂ O₂,
      ← IsScalarTower.algebraMap_apply A₂ O₂ T]

  have P4 : Algebra.IsPushout B O₂ R₁ T := TensorProduct.isPushout' (R := B) (S := R₁) (T := O₂)
  have Q1 : Algebra.IsPushout O O₂ R T :=
    (Algebra.IsPushout.comp_iff (R := O) (S := B) (R' := R) (S' := R₁) (T := O₂) (T' := T)).mpr P4

  have Q2 : Algebra.IsPushout A R A₂ T :=
    (Algebra.IsPushout.comp_iff (R := A) (S := O) (R' := A₂) (S' := O₂) (T := R) (T' := T)).mpr
      Q1.symm

  letI : Algebra A₂ (H ⊗[A] A₂) := Algebra.TensorProduct.rightAlgebra
  let φ : H ⊗[A] A₂ →ₐ[A] T := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom A H T)
    (IsScalarTower.toAlgHom A A₂ T) fun _ _ ↦ Commute.all _ _
  letI : Algebra (H ⊗[A] A₂) T := φ.toRingHom.toAlgebra
  haveI : IsScalarTower H (H ⊗[A] A₂) T := IsScalarTower.of_algebraMap_eq fun h ↦ by
    change algebraMap H T h = φ (h ⊗ₜ[A] 1)
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  haveI : IsScalarTower A₂ (H ⊗[A] A₂) T := IsScalarTower.of_algebraMap_eq fun y ↦ by
    change algebraMap A₂ T y = φ (1 ⊗ₜ[A] y)
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  haveI : IsScalarTower A (H ⊗[A] A₂) T := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A H (H ⊗[A] A₂), ← IsScalarTower.algebraMap_apply H _ T]
    rfl
  haveI : Algebra.IsPushout A H A₂ (H ⊗[A] A₂) := TensorProduct.isPushout
  have Q3 : Algebra.IsPushout H R (H ⊗[A] A₂) T :=
    (Algebra.IsPushout.comp_iff (R := A) (S := H) (R' := A₂) (S' := H ⊗[A] A₂) (T := R)
      (T' := T)).mp Q2
  have hloc : IsLocalization ((M.map (algebraMap A H)).map (algebraMap H (H ⊗[A] A₂))) T :=
    (Algebra.isLocalization_iff_isPushout (M.map (algebraMap A H)) R).mpr Q3.symm
  exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hloc,
    Algebra.Etale.baseChange (R := B) (A := O₂) (B := R₁)⟩

end WeilConjectures.Etale
end

end
