-- Prove2me | solution 1 for WeilConjectures.Etale.exists_abhyankar_data_of_isGaloisGroup
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:58.841011+00:00
-- url     : https://prove2.me/submissions/073fe8e1-b068-4257-a80b-940d9d7515bf

import Mathlib
import Theorems.hex_29.hex_f0.Thm_WeilConjectures_Etale_exists_unit_mul_pow_ramificationIdx
import Theorems.hex_7d.hex_24.Thm_WeilConjectures_Etale_finite_and_isDiscreteValuationRing_localization_of_isIntegralClosure
import Theorems.hex_1d.hex_d7.Thm_WeilConjectures_Etale_isSeparable_maximalIdeal_of_isSeparable_under
import Theorems.hex_8f.hex_10.Thm_WeilConjectures_Etale_isUnit_ramificationIdx_and_isSeparable_of_isGaloisGroup

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_abhyankar_data_of_isGaloisGroup`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open IsLocalRing

namespace WeilConjectures.Etale

/-- Local data for Abhyankar's lemma in a Galois extension -/
theorem _root_.solution
    {A K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L]
    (π : A) (hπ : Irreducible π) (n : ℕ) (hG : Nat.card G = n) (hn : IsUnit (n : A))
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    IsDiscreteValuationRing (Localization.AtPrime m) ∧ IsNoetherianRing (Localization.AtPrime m) ∧
      Algebra.EssFiniteType A (Localization.AtPrime m) ∧
      IsLocalHom (algebraMap A (Localization.AtPrime m)) ∧
      (∀ [IsLocalHom (algebraMap A (Localization.AtPrime m))],
        letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A)
          (maximalIdeal (Localization.AtPrime m))
        Algebra.IsSeparable (maximalIdeal A).ResidueField
          (maximalIdeal (Localization.AtPrime m)).ResidueField) ∧
      ∃ (πB : Localization.AtPrime m) (e d : ℕ) (w : (Localization.AtPrime m)ˣ),
        maximalIdeal (Localization.AtPrime m) = Ideal.span {πB} ∧ πB ≠ 0 ∧ 0 < e ∧ 0 < d ∧
        n = e * d ∧ IsUnit (e : Localization.AtPrime m) ∧
        algebraMap A (Localization.AtPrime m) π = w * πB ^ e := by
  have : FiniteDimensional K L := IsGaloisGroup.finiteDimensional G K L
  have : IsGalois K L := IsGaloisGroup.isGalois G K L
  have : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := A) (K := K) (L := L)
  obtain ⟨hfin, hdvr⟩ := finite_and_isDiscreteValuationRing_localization_of_isIntegralClosure
    A K L (integralClosure A L)
  have hcomm : SMulCommClass G K L := (inferInstance : IsGaloisGroup G K L).commutes
  have hfix : ∀ (g : G) (k : K), g • algebraMap K L k = algebraMap K L k := fun g k => by
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
  have : SMulCommClass G A L := ⟨fun g a x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', IsScalarTower.algebraMap_apply A K L, hfix]⟩
  have hGal : IsGaloisGroup G A (integralClosure A L) :=
    IsGaloisGroup.of_isFractionRing G A (integralClosure A L) K L

  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have hAB : Function.Injective (algebraMap A (integralClosure A L)) := fun x y h => hAL (by
    rw [IsScalarTower.algebraMap_apply A (integralClosure A L) L x,
      IsScalarTower.algebraMap_apply A (integralClosure A L) L y, h])
  have : FaithfulSMul A (integralClosure A L) :=
    (faithfulSMul_iff_algebraMap_injective A _).2 hAB
  have hBm : Function.Injective (algebraMap (integralClosure A L) (Localization.AtPrime m)) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors m)

  have hmax : (m.under A).IsMaximal := Ideal.IsMaximal.under A m
  have hm : m.under A = maximalIdeal A := IsLocalRing.eq_maximalIdeal hmax
  have hm0 : m ≠ ⊥ := by
    rintro rfl
    have : (⊥ : Ideal (integralClosure A L)).under A = ⊥ := Ideal.comap_bot_of_injective _ hAB
    exact IsDiscreteValuationRing.not_a_field A (hm ▸ this)
  have hBdvr := hdvr m hm0
  have hnoeth : IsNoetherianRing (integralClosure A L) := IsNoetherianRing.of_finite A _
  have hBnoeth : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ hnoeth
  have hloc : IsLocalHom (algebraMap A (Localization.AtPrime m)) := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have h1 : a ∈ m.under A := hm ▸ (mem_maximalIdeal a).2 hna
    have h2 : algebraMap (integralClosure A L) (Localization.AtPrime m) (algebraMap A _ a) ∈
        maximalIdeal (Localization.AtPrime m) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ m _).2 h1
    rw [← IsScalarTower.algebraMap_apply] at h2
    exact (mem_maximalIdeal _).1 h2 ha

  have hGU : IsUnit ((Nat.card G : ℕ) : A) := hG ▸ hn
  let _ := Localization.AtPrime.algebraOfLiesOver (m.under A) m
  have : Localization.AtPrime.IsLiesOverAlgebra (m.under A) m := ⟨rfl⟩
  obtain ⟨heU, hsep⟩ := isUnit_ramificationIdx_and_isSeparable_of_isGaloisGroup
    (A := A) (B := integralClosure A L) G hGU m

  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime m)
  have hπA : m.under A = Ideal.span {π} :=
    hm.trans ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ)
  have hπ0 : algebraMap A (Localization.AtPrime m) π ≠ 0 := by
    intro h0
    rw [IsScalarTower.algebraMap_apply A (integralClosure A L) (Localization.AtPrime m)] at h0
    exact hπ.ne_zero ((hBm.comp hAB) (h0.trans (by simp)))
  obtain ⟨u, hu⟩ := exists_unit_mul_pow_ramificationIdx m π hπA ϖ hϖ hπ0

  have hident := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (m.under A)
    (integralClosure A L) G
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (m.under A) m G] at hident
  have hnpos : 0 < n := hG ▸ Nat.card_pos
  have hne : n = m.ramificationIdx A *
      (((m.under A).primesOver (integralClosure A L)).ncard *
        Ideal.inertiaDegIn (m.under A) (integralClosure A L)) := by
    rw [← hG, ← hident]; ring
  refine ⟨hBdvr, hBnoeth, inferInstance, hloc,
    fun {_} => isSeparable_maximalIdeal_of_isSeparable_under m hm hsep, ϖ, m.ramificationIdx A,
    ((m.under A).primesOver (integralClosure A L)).ncard *
      Ideal.inertiaDegIn (m.under A) (integralClosure A L), u,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, hϖ.ne_zero,
    Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hne; omega,
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hne; omega, hne,
    by simpa using heU.map (algebraMap A (Localization.AtPrime m)), hu⟩

end WeilConjectures.Etale

end
