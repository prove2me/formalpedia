-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_eval_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:17.420944+00:00
-- url     : https://prove2.me/submissions/7812de39-a519-4266-98d9-43f70b0437b6

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_eval_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- A ring map from a finite product to a domain factors through one factor -/
theorem _root_.solution {I : Type} [Finite I] [DecidableEq I] (A : I → Type) [∀ i, CommRing (A i)]
    {Ω : Type} [CommRing Ω] [IsDomain Ω] (χ : (∀ i, A i) →+* Ω) :
    ∃ (i₀ : I) (τ : A i₀ →+* Ω), χ = τ.comp (Pi.evalRingHom A i₀) := by
  have : Fintype I := Fintype.ofFinite I
  let e : I → ∀ i, A i := fun i ↦ Pi.single i 1
  have hidem : ∀ i, χ (e i) = 0 ∨ χ (e i) = 1 := fun i ↦ by
    have h : χ (e i) * χ (e i) = χ (e i) := by
      rw [← map_mul]
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj; simp [e]
      · simp [e, hj]
    have : χ (e i) * (χ (e i) - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    rcases mul_eq_zero.1 this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  have hsum : ∑ i, e i = 1 := by
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  have hex : ∃ i₀, χ (e i₀) = 1 := by
    by_contra hcon
    push Not at hcon
    have : χ (∑ i, e i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ (hidem i).resolve_right (hcon i)
    rw [hsum, map_one] at this
    exact one_ne_zero this
  obtain ⟨i₀, hi₀⟩ := hex
  let τ : A i₀ →+* Ω :=
    { toFun := fun a ↦ χ (Pi.single i₀ a)
      map_one' := hi₀
      map_mul' := fun a b ↦ by rw [← map_mul, Pi.single_mul]
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [← map_add, Pi.single_add] }
  refine ⟨i₀, τ, RingHom.ext fun x ↦ ?_⟩
  have hx : x * e i₀ = Pi.single i₀ (x i₀) := by
    ext j
    by_cases hj : j = i₀
    · subst hj; simp [e]
    · simp [e, hj]
  have : χ x = χ x * χ (e i₀) := by rw [hi₀, mul_one]
  change χ x = χ (Pi.single i₀ (x i₀))
  rw [this, ← map_mul, hx]

variable (K : Type) [Field K]

end WeilConjectures.TraceFormula.Finiteness
end

end
