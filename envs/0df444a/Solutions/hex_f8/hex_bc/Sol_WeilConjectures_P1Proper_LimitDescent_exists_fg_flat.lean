-- Prove2me | solution 1 for WeilConjectures.P1Proper.LimitDescent.exists_fg_flat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:25:01.667687+00:00
-- url     : https://prove2.me/submissions/726821c5-575d-43f2-816e-05f9f6b5cd67

import Mathlib
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit
import Theorems.hex_8b.hex_ff.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_eq_zero_finset
import Theorems.hex_40.hex_8e.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_lift_finset
import Theorems.hex_3f.hex_d2.Thm_Module_Flat_exists_fg_subalgebra_flat_tensorProduct

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.LimitDescent.exists_fg_flat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open TensorProduct

namespace WeilConjectures.P1Proper.LimitDescent

universe u

section Limits

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]

end Limits

section Steps

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

end Steps

section Unramified

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

end Unramified

section Flat

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

/-- Flatness descends to a finitely generated subalgebra -/
theorem _root_.solution [IsNoetherianRing R₀] [Algebra.FiniteType R₀ R] [Algebra.FiniteType R S]
    (h : Module.Flat (R ⊗[R₀] B) ((R ⊗[R₀] B) ⊗[R] S)) :
    ∃ T : Subalgebra R₀ B, T.FG ∧ ∀ T' : Subalgebra R₀ B, T ≤ T' →
      Module.Flat (R ⊗[R₀] T') ((R ⊗[R₀] T') ⊗[R] S) := by
  classical
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing R₀ R
  have : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨R₁, ⟨g, hg⟩, -, hR₁⟩ := Module.Flat.exists_fg_subalgebra_flat_tensorProduct
    (R₀ := R) (R := R ⊗[R₀] B) (B₀ := S) ∅
  obtain ⟨T₁, -, hT₁, hlift⟩ := exists_fg_lift_finset (R := R) (Subalgebra.fg_bot (R := R₀) (A := B))
    g id
  set φ := rmap (R := R) T₁.val with hφ
  have hle : R₁ ≤ φ.range := by
    rw [← hg, Algebra.adjoin_le_iff]
    intro z hz
    obtain ⟨x, hx⟩ := hlift z hz
    exact ⟨x, hx⟩
  have : Algebra.FiniteType R₀ T₁ := (Subalgebra.fg_iff_finiteType T₁).mp hT₁
  have : IsNoetherianRing (R ⊗[R₀] T₁) := Algebra.FiniteType.isNoetherianRing R _
  obtain ⟨k, hk⟩ := (IsNoetherian.noetherian (RingHom.ker φ.toRingHom) :
    (RingHom.ker φ.toRingHom).FG)
  have hk0 : ∀ z ∈ k, LinearMap.rTensor R (rmap (R := R) T₁.val).toLinearMap (z ⊗ₜ[R] (1 : R)) = 0 := by
    intro z hz
    have : φ z = 0 := by
      have := Submodule.subset_span (R := R ⊗[R₀] T₁) hz
      rw [hk] at this
      exact this
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, ← hφ, this, zero_tmul]
  obtain ⟨T₂, h₁₂, hT₂, hzero⟩ := exists_fg_eq_zero_finset (R := R) R hT₁ k
    (fun z ↦ z ⊗ₜ[R] (1 : R)) hk0
  refine ⟨T₂, hT₂, fun T' hT' ↦ ?_⟩
  set ψ := rmap (R := R) (Subalgebra.inclusion (h₁₂.trans hT')) with hψ
  have hker : RingHom.ker φ.toRingHom ≤ RingHom.ker ψ.toRingHom := by
    rw [← hk, Ideal.span_le]
    intro z hz
    have h2 := congrArg (LinearMap.rTensor R
      (rmap (R := R) (Subalgebra.inclusion hT')).toLinearMap) (hzero z hz)
    rw [map_zero, rTensor_rmap_inclusion_trans, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply] at h2
    have h3 := congrArg (TensorProduct.rid R (R ⊗[R₀] T')) h2
    rw [TensorProduct.rid_tmul, one_smul, LinearEquiv.map_zero] at h3
    exact h3
  let ρ : R₁ →ₐ[R] R ⊗[R₀] T' :=
    ((Ideal.Quotient.liftₐ (RingHom.ker φ.toRingHom) ψ fun a ha ↦ hker ha).comp
      (Ideal.quotientKerEquivRange φ).symm.toAlgHom).comp (Subalgebra.inclusion hle)
  exact flat_tensor_of_algHom (S := S) ρ

end Flat

section Main

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

end Main

end WeilConjectures.P1Proper.LimitDescent
end

end
