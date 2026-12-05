-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_algHom_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:48.395731+00:00
-- url     : https://prove2.me/submissions/50f1f307-e935-457c-bbd6-6b577ee8562e

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_algHom_mem_range`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open Polynomial

namespace WeilConjectures.Etale

universe u v

set_option backward.isDefEq.respectTransparency false in

/-- A simple root of a polynomial in a field is reached by an étale algebra -/
theorem _root_.solution {A : Type u} {Ω : Type v} [CommRing A] [Field Ω]
    [Algebra A Ω] (F : A[X]) (γ : Ω) (hF : aeval γ F = 0) (hF' : aeval γ (derivative F) ≠ 0)
    (hlc : algebraMap A Ω F.leadingCoeff ≠ 0) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (φ : A' →ₐ[A] Ω), γ ∈ φ.range := by
  set s := F.leadingCoeff
  let As := Localization.Away s
  have hs : IsUnit (algebraMap A Ω s) := hlc.isUnit
  let _ : Algebra As Ω := (IsLocalization.Away.lift s hs).toAlgebra
  have _ : IsScalarTower A As Ω := IsScalarTower.of_algebraMap_eq (fun a ↦
    (IsLocalization.Away.lift_eq s hs a).symm)
  have hsu : IsUnit (algebraMap A As s) := IsLocalization.Away.algebraMap_isUnit s
  obtain ⟨u, hu⟩ := hsu.exists_left_inv
  let f : As[X] := C u * F.map (algebraMap A As)
  have hnt : Nontrivial As := by
    refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
    have := congrArg (algebraMap As Ω) h
    simp at this
  have hlcm : (F.map (algebraMap A As)).leadingCoeff = algebraMap A As s :=
    leadingCoeff_map_of_leadingCoeff_ne_zero _ hsu.ne_zero
  have hmonic : f.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlcm, hu])
  have huΩ : algebraMap As Ω u ≠ 0 := by
    intro h
    have := congrArg (algebraMap As Ω) hu
    rw [map_mul, h, zero_mul, map_one] at this
    exact zero_ne_one this
  let P : StandardEtalePair As :=
    { f := f, monic_f := hmonic, g := derivative f, cond := ⟨1, 0, 1, by ring⟩ }
  have hmap : P.HasMap γ := by
    refine ⟨?_, ?_⟩
    · change aeval γ f = 0
      simp only [f, map_mul, aeval_C, aeval_map_algebraMap, hF, mul_zero]
    · change IsUnit (aeval γ (derivative f))
      simp only [f, derivative_mul, derivative_C, zero_mul, zero_add, derivative_map, map_mul,
        aeval_C, aeval_map_algebraMap]
      exact (mul_ne_zero huΩ hF').isUnit
  let _ : Algebra A P.Ring := ((algebraMap As P.Ring).comp (algebraMap A As)).toAlgebra
  have _ : IsScalarTower A As P.Ring := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have _ : Algebra.Etale A P.Ring := Algebra.Etale.comp A As P.Ring
  exact ⟨P.Ring, inferInstance, inferInstance, inferInstance, (P.lift γ hmap).restrictScalars A,
    ⟨P.X, by simp⟩⟩

end WeilConjectures.Etale

end
