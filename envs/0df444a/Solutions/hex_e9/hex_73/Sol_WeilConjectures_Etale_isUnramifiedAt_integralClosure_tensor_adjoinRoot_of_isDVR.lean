-- Prove2me | solution 1 for WeilConjectures.Etale.isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isDVR
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:01.4073+00:00
-- url     : https://prove2.me/submissions/e7739152-189c-48cd-a2a0-85483105116c

import Mathlib
import Theorems.hex_4a.hex_e8.Thm_WeilConjectures_Etale_isLocalization_adjoinRoot_map
import Theorems.hex_5c.hex_ef.Thm_WeilConjectures_Etale_isLocalization_fractionRing_of_isIntegral_away
import Theorems.hex_09.hex_ac.Thm_WeilConjectures_Etale_isLocalization_of_isPushout_of_isLocalization
import Theorems.hex_a2.hex_61.Thm_WeilConjectures_Etale_isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isGaloisGroup
import Theorems.hex_09.hex_08.Thm_WeilConjectures_Etale_isUnramifiedAt_of_integralClosure_localization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isDVR`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

private theorem isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_eq
    {A K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L]
    (π : A) (hπ : Irreducible π) (n : ℕ) (hG : Nat.card G = n) (hn : IsUnit (n : A))
    (q : A[X]) (hq : q = X ^ n - C π)
    (Q : Ideal (integralClosure (AdjoinRoot q) (AdjoinRoot q ⊗[A] L))) [Q.IsPrime]
    (hQ : integralClosureTensorMap A (integralClosure A L) L (AdjoinRoot q)
      (algebraMap A _ π) ∈ Q) :
    Algebra.IsUnramifiedAt (AdjoinRoot q) Q := by
  subst hq
  exact isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isGaloisGroup (K := K) G π hπ n hG hn
    Q hQ

/-- Unramifiedness after adjoining an n-th root, at primes over a discrete valuation -/
theorem _root_.solution
    {R Rπ E K L : Type*} [CommRing R] [IsDomain R] (π : R) [CommRing Rπ] [Algebra R Rπ]
    [IsLocalization.Away π Rπ] [CommRing E] [IsDomain E] [Algebra R E] [Algebra Rπ E]
    [IsScalarTower R Rπ E] [Algebra.IsIntegral Rπ E] (hinj : Function.Injective (algebraMap Rπ E))
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra E L] [IsFractionRing E L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R E L]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L]
    (n : ℕ) (hG : Nat.card G = n) (hn : IsUnit (n : R)) (p : R[X]) (hp : p = X ^ n - C π)
    (Q : Ideal (integralClosure (AdjoinRoot p) (AdjoinRoot p ⊗[R] E))) [Q.IsPrime]
    (𝔭 : Ideal R) [𝔭.IsPrime]
    (h𝔭 : (Q.comap (algebraMap (AdjoinRoot p) _)).comap (algebraMap R (AdjoinRoot p)) = 𝔭)
    [IsDiscreteValuationRing (Localization.AtPrime 𝔭)]
    (hπ : Irreducible (algebraMap R (Localization.AtPrime 𝔭) π)) :
    Algebra.IsUnramifiedAt (AdjoinRoot p) Q := by
  let R₁ := AdjoinRoot p
  let E₁ := R₁ ⊗[R] E
  let B₁ := integralClosure R₁ E₁
  let A := Localization.AtPrime 𝔭
  let S := 𝔭.primeCompl
  let ϖ : A := algebraMap R A π
  have hϖ : Irreducible ϖ := hπ
  have hπ𝔭 : π ∈ 𝔭 := by
    by_contra h
    exact hϖ.not_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff A 𝔭 π).2 h)
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn

  let _ : Algebra A K := IsLocalization.localizationAlgebraOfSubmonoidLe A K S (nonZeroDivisors R)
    𝔭.primeCompl_le_nonZeroDivisors
  have : IsScalarTower R A K := IsLocalization.localization_isScalarTower_of_submonoid_le A K S
    (nonZeroDivisors R) 𝔭.primeCompl_le_nonZeroDivisors
  have : IsFractionRing A K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S A K
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R A K,
      ← IsScalarTower.algebraMap_apply A K L]

  let q : A[X] := p.map (algebraMap R A)
  have hq : q = X ^ n - C ϖ := by
    simp only [q, hp, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ϖ]
  let O₁ := AdjoinRoot q
  have hmon : p.Monic := hp ▸ monic_X_pow_sub_C π hn0
  let _ : Algebra R₁ O₁ := (AdjoinRoot.map (algebraMap R A) p q dvd_rfl).toAlgebra
  have hlocO : IsLocalization (Algebra.algebraMapSubmonoid R₁ S) O₁ :=
    isLocalization_adjoinRoot_map S p hmon rfl
  have : IsScalarTower R R₁ O₁ := IsScalarTower.of_algebraMap_eq fun r => by
    show _ = AdjoinRoot.map (algebraMap R A) p q dvd_rfl (AdjoinRoot.of p r)
    rw [AdjoinRoot.map_of, AdjoinRoot.algebraMap_eq', RingHom.comp_apply]

  have hlocL : IsLocalization (Algebra.algebraMapSubmonoid E S) L :=
    isLocalization_fractionRing_of_isIntegral_away (Cπ := Rπ) π hinj 𝔭 hπ

  let P := O₁ ⊗[A] L
  let _ : Algebra L P := Algebra.TensorProduct.rightAlgebra
  have tALP : IsScalarTower A L P := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap A O₁ a ⊗ₜ 1 = 1 ⊗ₜ algebraMap A L a
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul a
  have tR₁O₁P : IsScalarTower R₁ O₁ P := inferInstance
  let _ : Algebra E P := ((algebraMap L P).comp (algebraMap E L)).toAlgebra
  have tELP : IsScalarTower E L P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have tRLP : IsScalarTower R L P := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R A L, ← IsScalarTower.algebraMap_apply A L P,
      ← IsScalarTower.algebraMap_apply R A P]
  have tRR₁P : IsScalarTower R R₁ P := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R₁ O₁ P, ← IsScalarTower.algebraMap_apply R R₁ O₁,
      ← IsScalarTower.algebraMap_apply R O₁ P]
  have tREP : IsScalarTower R E P := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply E L P, ← IsScalarTower.algebraMap_apply R E L,
      ← IsScalarTower.algebraMap_apply R L P]
  let fE₁ : E₁ →ₐ[R] P := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R R₁ P)
    (IsScalarTower.toAlgHom R E P) (fun _ _ => mul_comm _ _)
  let _ : Algebra E₁ P := fE₁.toRingHom.toAlgebra
  have hfE₁ : ∀ x, algebraMap E₁ P x = fE₁ x := fun _ => rfl
  have tRE₁P : IsScalarTower R E₁ P := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hfE₁, AlgHom.commutes]
  have tR₁E₁P : IsScalarTower R₁ E₁ P := IsScalarTower.of_algebraMap_eq fun x => by
    rw [hfE₁]
    show _ = fE₁ (x ⊗ₜ 1)
    rw [show fE₁ (x ⊗ₜ 1) = _ from Algebra.TensorProduct.lift_tmul _ _ _ x 1, map_one, mul_one]
    rfl
  let _ : Algebra E E₁ := Algebra.TensorProduct.rightAlgebra
  have tEE₁P : IsScalarTower E E₁ P := IsScalarTower.of_algebraMap_eq fun e => by
    rw [hfE₁]
    show _ = fE₁ (1 ⊗ₜ e)
    rw [show fE₁ (1 ⊗ₜ e) = _ from Algebra.TensorProduct.lift_tmul _ _ _ 1 e, map_one, one_mul]
    rfl
  have tREE₁ : IsScalarTower R E E₁ := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap R E₁ r = (1 : R₁) ⊗ₜ algebraMap R E r
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hpushE : Algebra.IsPushout R R₁ E E₁ := TensorProduct.isPushout
  have hpushP : Algebra.IsPushout A L O₁ P := TensorProduct.isPushout'

  have hlocP : IsLocalization (Algebra.algebraMapSubmonoid E₁ S) P :=
    isLocalization_of_isPushout_of_isLocalization (C := R) (A := A) (C₁ := R₁) (O₁ := O₁) (E := E)
      (L := L) (E₁ := E₁) (P := P) S
  have hM : Algebra.algebraMapSubmonoid E₁ (Algebra.algebraMapSubmonoid R₁ S) =
      Algebra.algebraMapSubmonoid E₁ S := by
    ext x
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, (IsScalarTower.algebraMap_apply R R₁ E₁ s).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨s, hs, rfl⟩, (IsScalarTower.algebraMap_apply R R₁ E₁ s).symm⟩
  have hlocP' : IsLocalization (Algebra.algebraMapSubmonoid E₁
      (Algebra.algebraMapSubmonoid R₁ S)) P := hM ▸ hlocP

  have hπQ : algebraMap R₁ B₁ (algebraMap R R₁ π) ∈ Q := by
    have h := hπ𝔭
    rw [← h𝔭] at h
    exact h
  refine isUnramifiedAt_of_integralClosure_localization (R := R₁) (D := E₁) (O := O₁) (P := P)
    (Algebra.algebraMapSubmonoid R₁ S) Q ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩ hsQ
    apply hs
    rw [← h𝔭]
    exact hsQ
  · intro Q' _ hQ'
    refine isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_eq (K := K) G ϖ hϖ n hG
      (by simpa using hn.map (algebraMap R A)) q hq Q' ?_
    have hmem : integralClosureLocalizationMap R₁ E₁ O₁ P (algebraMap R₁ B₁ (algebraMap R R₁ π))
        ∈ Q' := by
      rw [← hQ'] at hπQ
      exact hπQ
    convert hmem using 1
    refine Subtype.ext ?_
    show (1 : O₁) ⊗ₜ[A] algebraMap (integralClosure A L) L (algebraMap A _ ϖ) =
      algebraMap E₁ P (algebraMap R₁ E₁ (algebraMap R R₁ π))
    rw [← IsScalarTower.algebraMap_apply A (integralClosure A L) L,
      ← IsScalarTower.algebraMap_apply R R₁ E₁, ← IsScalarTower.algebraMap_apply R E₁ P,
      IsScalarTower.algebraMap_apply R A P]
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul ϖ).symm

end WeilConjectures.Etale

end
