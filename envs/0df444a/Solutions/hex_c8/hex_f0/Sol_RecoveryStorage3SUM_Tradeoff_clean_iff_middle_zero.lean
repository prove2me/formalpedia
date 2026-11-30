-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.clean_iff_middle_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:11:07.524131+00:00
-- url     : https://prove2.me/submissions/e1f91c27-cf63-4d20-a0fb-82ffc7a9d535

import Mathlib
set_option autoImplicit false
theorem solution (Cs : Finset ℤ) (p c : ℤ) :
    (∀ c' ∈ Cs, c' % p = c % p → c' = c) ↔
      ∀ Q : Finset (ℤ × ℤ), (∀ x ∈ Q, (x.1 + x.2) % p = c % p) →
        (Q.filter (fun x => x.1 + x.2 ∈ Cs ∧ x.1 + x.2 ≠ c)).card = 0 := by
  constructor
  · intro hclean Q hQ
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x hx ⟨hm, hne⟩
    exact hne (hclean _ hm (hQ x hx))
  · intro h c' hc' hmod
    by_contra hne
    have := h {(c', 0)} (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      simpa using hmod)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this (Finset.mem_singleton_self _) ⟨by simpa using hc', by simpa using hne⟩
