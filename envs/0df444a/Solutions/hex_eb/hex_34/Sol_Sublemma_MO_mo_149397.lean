-- Prove2me | solution 1 for Sublemma.MO.mo_149397
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:32:09.263992+00:00
-- url     : https://prove2.me/submissions/4236724e-731e-43f3-948a-b39626d9a5b8

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

set_option autoImplicit false

theorem solution : ∀ n : ℕ, 0 < n → ∀ X : Fin n → ℝ, ∀ t : ℝ,
    t ≤ (∑ i, X i) / n → ∃ i, t ≤ X i := by
  intro n hn X t h
  by_contra hc
  push Not at hc
  have hlt : ∑ i, X i < ∑ _i : Fin n, t :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ => hc i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  rw [le_div_iff₀ (by exact_mod_cast hn)] at h
  linarith
