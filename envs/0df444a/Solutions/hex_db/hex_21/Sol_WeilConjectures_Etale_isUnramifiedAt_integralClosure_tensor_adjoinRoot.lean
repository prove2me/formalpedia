-- Prove2me | solution 1 for WeilConjectures.Etale.isUnramifiedAt_integralClosure_tensor_adjoinRoot
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:20.65389+00:00
-- url     : https://prove2.me/submissions/4c08c397-b198-471d-aa4b-d3b4b0125e0d

import Mathlib
import Theorems.hex_e5.hex_98.Thm_WeilConjectures_Etale_exists_ringEquiv_tensor_fractionRing_away_of_algebras
import Theorems.hex_0a.hex_07.Thm_WeilConjectures_Etale_formallyUnramified_and_integralClosure_baseChange
import Theorems.hex_81.hex_93.Thm_WeilConjectures_Etale_generic_flat_normal_baseChange
import Theorems.hex_7d.hex_69.Thm_WeilConjectures_Etale_isDomain_adjoinRoot_X_pow_sub_C
import Theorems.hex_b9.hex_58.Thm_WeilConjectures_Etale_isIntegral_baseChange_adjoinRoot_uniformizer
import Theorems.hex_b4.hex_29.Thm_WeilConjectures_Etale_algebraMap_baseChange_eq
import Theorems.hex_bd.hex_c9.Thm_WeilConjectures_Etale_isUnramifiedAt_aux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isUnramifiedAt_integralClosure_tensor_adjoinRoot`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct IsLocalRing

namespace WeilConjectures.Etale

set_option maxHeartbeats 300000 in

private lemma injective_algebraMap_away {A B : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [Algebra A B]
    (π : A) (hπ : Irreducible π) (πB : B) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (w : Bˣ)
    (hw : algebraMap A B π = w * πB ^ e) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Module.Flat (AdjoinRoot (X ^ (e * d) - C π)) (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))) →
    Function.Injective (algebraMap (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))) (Localization.Away (algebraMap A (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))) π))) := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  intro hflat
  have hO₁ : IsDomain (AdjoinRoot (X ^ (e * d) - C π)) :=
    isDomain_adjoinRoot_X_pow_sub_C π hπ (e * d) (Nat.mul_pos he hd)
  have hπO : algebraMap A (AdjoinRoot (X ^ (e * d) - C π)) π ≠ 0 := by
    intro h0
    have hdeg : (X ^ (e * d) - C π).degree ≠ 0 := by
      rw [degree_X_pow_sub_C (Nat.mul_pos he hd)]; exact_mod_cast (Nat.mul_pos he hd).ne'
    rw [AdjoinRoot.algebraMap_eq] at h0
    exact hπ.ne_zero (AdjoinRoot.of.injective_of_degree_ne_zero hdeg (h0.trans (map_zero _).symm))
  have hAO : IsScalarTower A (AdjoinRoot (X ^ (e * d) - C π)) (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
  refine IsLocalization.injective (M := Submonoid.powers (algebraMap A (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))) π)) _ ?_
  rw [Submonoid.powers_le]
  have hreg : IsSMulRegular (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))) (algebraMap A (AdjoinRoot (X ^ (e * d) - C π)) π) :=
    Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero hπO)
  rw [IsScalarTower.algebraMap_apply A (AdjoinRoot (X ^ (e * d) - C π)) (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))) π]
  refine mem_nonZeroDivisors_iff_right.2 fun x hx => hreg ?_
  simp only [smul_zero, Algebra.smul_def]
  exact ((mul_comm _ _).trans hx).trans (mul_zero _).symm

set_option maxHeartbeats 300000 in

/-- Unramifiedness after adjoining a root, over a localized prime -/
theorem _root_.solution
    {A BA B L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing BA] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Field L]
    [Algebra A BA] [Algebra A B] [Algebra A L] [Algebra BA B] [Algebra BA L] [Algebra B L]
    [IsScalarTower A BA B] [IsScalarTower A BA L] [IsScalarTower A B L] [IsScalarTower BA B L]
    [IsFractionRing B L] [Algebra.IsIntegral A BA]
    (m : Ideal BA) [m.IsPrime] [IsLocalization.AtPrime B m]
    [IsNoetherianRing B] [Algebra.EssFiniteType A B]
    [(maximalIdeal B).LiesOver (maximalIdeal A)]
    (π : A) (hπ : Irreducible π) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB})
    (hπB0 : πB ≠ 0) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (heB : IsUnit (e : B)) (w : Bˣ)
    (hw : algebraMap A B π = w * πB ^ e)
    (hsepAB : letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) (maximalIdeal B)
      Algebra.IsSeparable (maximalIdeal A).ResidueField (maximalIdeal B).ResidueField)
    (Q : Ideal (integralClosure (AdjoinRoot (X ^ (e * d) - C π))
      (AdjoinRoot (X ^ (e * d) - C π) ⊗[A] L))) [Q.IsPrime]
    (hQ : ∀ s ∈ m.primeCompl,
      integralClosureTensorMap A BA L (AdjoinRoot (X ^ (e * d) - C π)) s ∉ Q) :
    Algebra.IsUnramifiedAt (AdjoinRoot (X ^ (e * d) - C π)) Q := by
  have hirr : Irreducible πB := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hπB
  obtain ⟨ι, hιl, hιr⟩ :=
    exists_ringEquiv_tensor_fractionRing_away_of_algebras (L := L) π πB hirr e d he hd w hw
  obtain ⟨hFU, -, hint⟩ :=
    formallyUnramified_and_integralClosure_baseChange π hπ πB hπB hπB0 e d he hd heB w hw hsepAB
  obtain ⟨-, hflat, -⟩ :=
    generic_flat_normal_baseChange π hπ πB hπB hπB0 e d he hd heB w hw hsepAB
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  have hAO : IsScalarTower A (AdjoinRoot (X ^ (e * d) - C π))
      (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
  exact WeilConjectures.Etale.isUnramifiedAt_aux m π ι hιl hιr hint
    (injective_algebraMap_away π hπ πB e d he hd w hw hflat)
    (WeilConjectures.Etale.algebraMap_baseChange_eq π πB e d w hw)
    (isIntegral_baseChange_adjoinRoot_uniformizer π πB e d he hd w hw) Q hQ

end WeilConjectures.Etale

end
