-- Prove2me | solution 1 for WeilConjectures.Etale.exists_ringEquiv_tensor_fractionRing_away_of_algebras
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:23:41.872166+00:00
-- url     : https://prove2.me/submissions/1b15aad9-cfed-400a-aa67-4adc8a890184

import Mathlib
import Definitions.hex_63.hex_b9.Def_WeilConjectures_Etale_GenericFibreRing
import Theorems.hex_96.hex_2a.Thm_WeilConjectures_Etale_bijective_genericFwd
import Theorems.hex_fb.hex_50.Thm_WeilConjectures_Etale_genericFwd_algebraMap
import Theorems.hex_99.hex_3d.Thm_WeilConjectures_Etale_isLocalization_rTensor_of_isLocalization
import Theorems.hex_10.hex_06.Thm_WeilConjectures_Etale_isUnit_uniformizer_away
import Theorems.hex_7c.hex_c3.Thm_WeilConjectures_Etale_tensorToBaseChange_includeRight
import Theorems.hex_1e.hex_d9.Thm_WeilConjectures_Etale_tensorToBaseChange_tmul

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_ringEquiv_tensor_fractionRing_away_of_algebras`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

private lemma algEquiv_comp_apply_of_eq {R P T U : Type*} [CommRing R] [CommRing P] [CommRing T]
    [CommRing U] [Algebra R P] [Algebra R T] (eL : P ≃ₐ[R] T) (g : T →+* U) {x : P} {r : R}
    (hx : x = algebraMap R P r) : g (eL x) = g (algebraMap R T r) := by
  rw [hx, AlgEquiv.commutes]

set_option maxHeartbeats 400000 in

private theorem exists_ringEquiv_tensor_fractionRing_away_aux
    {A B L : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Field L]
    [Algebra A B] [Algebra A L] [Algebra B L] [IsScalarTower A B L] [IsFractionRing B L]
    (π : A) (πB : B) (hirr : Irreducible πB) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (w : Bˣ)
    (hw : algebraMap A B π = w * πB ^ e) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    ∃ ι : (AdjoinRoot (X ^ (e * d) - C π) ⊗[A] L) ≃+*
        Localization.Away (algebraMap A (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
          AdjoinRoot (X ^ e - C (w : B))) π),
      (∀ o : AdjoinRoot (X ^ (e * d) - C π), ι (o ⊗ₜ 1) =
        algebraMap _ _ (o ⊗ₜ[AdjoinRoot (X ^ e - C π)] (1 : AdjoinRoot (X ^ e - C (w : B))))) ∧
      (∀ b : B, ι ((1 : AdjoinRoot (X ^ (e * d) - C π)) ⊗ₜ algebraMap B L b) =
        algebraMap _ _ ((1 : AdjoinRoot (X ^ (e * d) - C π)) ⊗ₜ[AdjoinRoot (X ^ e - C π)]
          AdjoinRoot.of (X ^ e - C (w : B)) b)) := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  have hunitTR : ∀ b : B, b ≠ 0 → IsUnit (algebraMap (B ⊗[A] AdjoinRoot (X ^ (e * d) - C π))
      (Localization.Away (algebraMap A (B ⊗[A] AdjoinRoot (X ^ (e * d) - C π)) π))
      (algebraMap B _ b)) := by
    intro b hb
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hirr
    rw [map_mul, map_mul, map_pow, map_pow]
    exact ((u.isUnit.map _).map _).mul ((isUnit_uniformizer_away π πB e d w hw he.ne').pow n)
  have hmon : (X ^ (e * d) - C π : A[X]).Monic := monic_X_pow_sub_C π (Nat.mul_pos he hd).ne'
  have : Module.Free A (AdjoinRoot (X ^ (e * d) - C π)) := hmon.free_adjoinRoot
  let _ : Algebra (B ⊗[A] AdjoinRoot (X ^ (e * d) - C π)) (L ⊗[A] AdjoinRoot (X ^ (e * d) - C π)) :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B L)
      (AlgHom.id A (AdjoinRoot (X ^ (e * d) - C π)))).toRingHom.toAlgebra
  have halg : algebraMap (B ⊗[A] AdjoinRoot (X ^ (e * d) - C π))
      (L ⊗[A] AdjoinRoot (X ^ (e * d) - C π)) =
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B L)
        (AlgHom.id A (AdjoinRoot (X ^ (e * d) - C π)))).toRingHom := rfl
  have hloc1 := isLocalization_rTensor_of_isLocalization (A := A) (B := B) (L := L)
    (O := AdjoinRoot (X ^ (e * d) - C π)) (nonZeroDivisors B) le_rfl halg
  have hπB0 : algebraMap A B π ≠ 0 := by
    rw [hw]; exact mul_ne_zero w.ne_zero (pow_ne_zero _ hirr.ne_zero)
  have hloc2 : IsLocalization (Algebra.algebraMapSubmonoid (B ⊗[A] AdjoinRoot (X ^ (e * d) - C π))
      (nonZeroDivisors B))
      (Localization.Away (algebraMap A (B ⊗[A] AdjoinRoot (X ^ (e * d) - C π)) π)) := by
    refine IsLocalization.of_le (Submonoid.powers
      (algebraMap A (B ⊗[A] AdjoinRoot (X ^ (e * d) - C π)) π)) _ ?_ ?_
    · rw [Submonoid.powers_le]
      exact ⟨algebraMap A B π, mem_nonZeroDivisors_of_ne_zero hπB0,
        (IsScalarTower.algebraMap_apply A B _ π).symm⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact hunitTR b (nonZeroDivisors.ne_zero hb)
  let eL : (L ⊗[A] AdjoinRoot (X ^ (e * d) - C π)) ≃ₐ[B ⊗[A] AdjoinRoot (X ^ (e * d) - C π)]
      Localization.Away (algebraMap A (B ⊗[A] AdjoinRoot (X ^ (e * d) - C π)) π) :=
    IsLocalization.algEquiv (Algebra.algebraMapSubmonoid _ (nonZeroDivisors B)) _ _
  have hcomm_left : ∀ o : AdjoinRoot (X ^ (e * d) - C π),
      Algebra.TensorProduct.comm A (AdjoinRoot (X ^ (e * d) - C π)) L (o ⊗ₜ 1) =
        algebraMap (B ⊗[A] AdjoinRoot (X ^ (e * d) - C π)) _ ((1 : B) ⊗ₜ o) := by
    intro o
    rw [Algebra.TensorProduct.comm_tmul, halg]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
      map_one, AlgHom.id_apply]
  have hcomm_right : ∀ b : B,
      Algebra.TensorProduct.comm A (AdjoinRoot (X ^ (e * d) - C π)) L
        ((1 : AdjoinRoot (X ^ (e * d) - C π)) ⊗ₜ algebraMap B L b) =
        algebraMap (B ⊗[A] AdjoinRoot (X ^ (e * d) - C π)) _ (b ⊗ₜ 1) := by
    intro b
    rw [Algebra.TensorProduct.comm_tmul, halg]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
      IsScalarTower.coe_toAlgHom', AlgHom.id_apply]
  refine ⟨((Algebra.TensorProduct.comm A (AdjoinRoot (X ^ (e * d) - C π)) L).toRingEquiv.trans
      eL.toRingEquiv).trans (RingEquiv.ofBijective (genericFwd π πB e d w hw)
        (bijective_genericFwd π πB e d w hw he.ne')), fun o => ?_, fun b => ?_⟩
  · exact (algEquiv_comp_apply_of_eq eL (genericFwd π πB e d w hw) (hcomm_left o)).trans
      ((genericFwd_algebraMap π πB e d w hw _).trans
        (congrArg (algebraMap _ _) (tensorToBaseChange_includeRight π πB e d w hw o)))
  · exact (algEquiv_comp_apply_of_eq eL (genericFwd π πB e d w hw) (hcomm_right b)).trans
      ((genericFwd_algebraMap π πB e d w hw _).trans
        (congrArg (algebraMap _ _) (tensorToBaseChange_tmul π πB e d w hw b 1)))

/-- $O_1\otimes_AL\cong S[1/\pi]$, with $S[1/\pi]$ named -/
theorem _root_.solution
    {A B L : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Field L]
    [Algebra A B] [Algebra A L] [Algebra B L] [IsScalarTower A B L] [IsFractionRing B L]
    (π : A) (πB : B) (hirr : Irreducible πB) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (w : Bˣ)
    (hw : algebraMap A B π = w * πB ^ e) :
    ∃ ι : (AdjoinRoot (X ^ (e * d) - C π) ⊗[A] L) ≃+* genericFibreRing π πB e d w hw,
      (∀ o : AdjoinRoot (X ^ (e * d) - C π), ι (o ⊗ₜ 1) = genericFibreLeft π πB e d w hw o) ∧
      (∀ b : B, ι ((1 : AdjoinRoot (X ^ (e * d) - C π)) ⊗ₜ algebraMap B L b) =
        genericFibreRight π πB e d w hw b) := by
  obtain ⟨ι, h1, h2⟩ :=
    exists_ringEquiv_tensor_fractionRing_away_aux (L := L) π πB hirr e d he hd w hw
  exact ⟨ι, h1, h2⟩

end WeilConjectures.Etale

end
