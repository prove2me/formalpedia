-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.phi_variance_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:18.941021+00:00
-- url     : https://prove2.me/submissions/d3fd98fc-e00d-409e-beca-ea51f8d397c6

import Mathlib

set_option autoImplicit false

theorem solution (S : Finset (ℤ × ℤ)) (c : ℤ) :
    (S.card : ℤ) * ∑ x ∈ S, (x.1 + x.2 - c) ^ 2 =
        ((S.card : ℤ) * c - ∑ x ∈ S, (x.1 + x.2)) ^ 2 +
          ((S.card : ℤ) * ∑ x ∈ S, (x.1 + x.2) ^ 2 - (∑ x ∈ S, (x.1 + x.2)) ^ 2) ∧
      (∑ x ∈ S, (x.1 + x.2)) ^ 2 ≤ (S.card : ℤ) * ∑ x ∈ S, (x.1 + x.2) ^ 2 := by
  have hexp : ∑ x ∈ S, (x.1 + x.2 - c) ^ 2 =
      ∑ x ∈ S, (x.1 + x.2) ^ 2 - 2 * c * ∑ x ∈ S, (x.1 + x.2) + (S.card : ℤ) * c ^ 2 := by
    have : ∀ x ∈ S, (x.1 + x.2 - c) ^ 2 = (x.1 + x.2) ^ 2 - 2 * c * (x.1 + x.2) + c ^ 2 :=
      fun x _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  refine ⟨by rw [hexp]; ring, ?_⟩
  have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun x => x.1 + x.2)
  exact_mod_cast this
