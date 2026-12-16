-- Prove2me | solution 1 for Sublemma.MO.mo_147042
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:33:03.104905+00:00
-- url     : https://prove2.me/submissions/015670e3-f91e-4a11-ba0b-73055df1e8ce

import Mathlib.Data.Nat.Choose.Multinomial

set_option autoImplicit false

theorem solution : ∀ s n : ℕ,
    (∑ k ∈ (Finset.univ : Finset (Fin s)).piAntidiag n,
      Nat.multinomial (Finset.univ : Finset (Fin s)) k) = s ^ n := by
  intro s n
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin s)) (fun _ => (1 : ℕ)) n
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, one_pow,
    Finset.prod_const_one, Nat.cast_id] at h
  exact h.symm
