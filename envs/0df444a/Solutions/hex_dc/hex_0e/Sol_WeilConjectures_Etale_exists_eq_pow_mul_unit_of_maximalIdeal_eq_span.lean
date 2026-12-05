-- Prove2me | solution 1 for WeilConjectures.Etale.exists_eq_pow_mul_unit_of_maximalIdeal_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:10.343665+00:00
-- url     : https://prove2.me/submissions/87b8fcee-04dc-40f3-966d-7a096dedb371

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_eq_pow_mul_unit_of_maximalIdeal_eq_span`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open IsLocalRing

namespace WeilConjectures.Etale

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Elements of a noetherian local ring with principal maximal ideal -/
theorem _root_.solution (y : R)
    (hy : maximalIdeal R = Ideal.span {y}) {x : R} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : R), IsUnit u ∧ x = y ^ n * u := by
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top
  have hex : ∃ k, x ∉ maximalIdeal R ^ k := by
    by_contra h
    push Not at h
    apply hx
    have : x ∈ ⨅ k : ℕ, maximalIdeal R ^ k := Ideal.mem_iInf.2 h
    rwa [hK, Ideal.mem_bot] at this
  classical
  let k := Nat.find hex
  have hk : x ∉ maximalIdeal R ^ k := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0; apply hk; rw [h0, pow_zero, Ideal.one_eq_top]; trivial
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hxn : x ∈ maximalIdeal R ^ n := by
    have := Nat.find_min hex (show n < k by omega)
    push Not at this; exact this
  rw [hy, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hxn
  obtain ⟨u, hu⟩ := hxn
  refine ⟨n, u, ?_, by rw [← hu, mul_comm]⟩
  by_contra hu'
  apply hk
  rw [hn, hy, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have hum : u ∈ maximalIdeal R := hu'
  rw [hy, Ideal.mem_span_singleton'] at hum
  obtain ⟨v, hv⟩ := hum
  exact ⟨v, by rw [← hu, ← hv, pow_succ]; ring⟩

end WeilConjectures.Etale

end
