-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.APIdeal.exists_algHom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:17.005313+00:00
-- url     : https://prove2.me/submissions/9e559230-384f-4c97-a18a-69ac0bd4375b

import Mathlib
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty
import Theorems.hex_34.hex_d3.Thm_WeilConjectures_ArtinApprox_sub_mem_of_forall_X

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.APIdeal.exists_algHom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox

open IsLocalRing MvPolynomial

universe u v

section Implication

variable {A : Type u} [CommRing A]

/-- The approximation property lifts algebra maps to the completion up to any order -/
theorem _root_.solution {I : Ideal A} (hA : APIdeal A I) {C : Type v} [CommRing C]
    [Algebra A C] [Algebra.FinitePresentation A C] (τ : C →ₐ[A] AdicCompletion I A) (c : ℕ) :
    ∃ σ : C →ₐ[A] A, ∀ x : C, algebraMap A (AdicCompletion I A) (σ x) - τ x ∈
      (I ^ c).map (algebraMap A (AdicCompletion I A)) := by
  obtain ⟨N, g, hg, hker⟩ := Algebra.FinitePresentation.out (R := A) (A := C)
  obtain ⟨r, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hker
  set ŷ : Fin N → AdicCompletion I A := fun j ↦ τ (g (X j)) with hŷ
  have hτg : aeval ŷ = τ.comp g := MvPolynomial.algHom_ext fun j ↦ by simp [ŷ]
  have hfker : ∀ i, f i ∈ RingHom.ker g.toRingHom := fun i ↦ by
    rw [← hf]; exact Submodule.subset_span ⟨i, rfl⟩
  have hŷf : ∀ i, aeval ŷ (f i) = 0 := fun i ↦ by
    rw [hτg, AlgHom.comp_apply]
    have := hfker i
    rw [RingHom.mem_ker] at this
    change τ (g (f i)) = 0
    rw [show g (f i) = 0 from this, map_zero]
  obtain ⟨y, hy, hyc⟩ := hA N r f ŷ hŷf c
  have hle : RingHom.ker g.toRingHom ≤ RingHom.ker (aeval (R := A) y).toRingHom := by
    rw [← hf, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hy i
  let e := Ideal.quotientKerAlgEquivOfSurjective hg
  let σ : C →ₐ[A] A :=
    (Ideal.Quotient.liftₐ (RingHom.ker g.toRingHom) (aeval y) fun a ha ↦ hle ha).comp
      e.symm.toAlgHom
  have hσg : ∀ p, σ (g p) = aeval y p := by
    intro p
    have : e.symm (g p) = Ideal.Quotient.mk _ p := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      rfl
    change Ideal.Quotient.liftₐ (RingHom.ker g.toRingHom) (aeval y) (fun a ha ↦ hle ha)
      (e.symm (g p)) = _
    rw [this]
    rfl
  refine ⟨σ, fun x ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hg x
  have key := sub_mem_of_forall_X ((Algebra.ofId A (AdicCompletion I A)).comp (σ.comp g))
    (τ.comp g) ((I ^ c).map (algebraMap A (AdicCompletion I A))) (fun j ↦ by
      simpa [hσg, ŷ] using hyc j) p
  simpa using key

end Implication

end WeilConjectures.ArtinApprox
end

end
