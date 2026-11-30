-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.expansion_reads
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:41:29.07759+00:00
-- url     : https://prove2.me/submissions/d79465e4-04bf-4390-94f2-44b2ca069651

import Mathlib

set_option autoImplicit false

theorem solution (S M : Finset (ℤ × ℤ)) (Ahat : Finset ℤ) (c : ℤ)
    (hS : ∀ x ∈ S, x.1 ∈ Ahat) (hsplit : ∀ x ∈ S, x ∈ M ∨ x.1 + x.2 = c)
    (hA : Ahat.card ≤ M.card) :
    S.card ≤ 2 * M.card := by
  have hsub : S ⊆ M ∪ S.filter (fun x => x.1 + x.2 = c) := by
    intro x hx
    rcases hsplit x hx with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
  have hc : (S.filter (fun x => x.1 + x.2 = c)).card ≤ Ahat.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact hS x (Finset.mem_filter.mp hx).1
    · intro x hx y hy hxy
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      apply Prod.ext hxy
      linarith
  calc S.card ≤ (M ∪ S.filter (fun x => x.1 + x.2 = c)).card := Finset.card_le_card hsub
    _ ≤ M.card + (S.filter (fun x => x.1 + x.2 = c)).card := Finset.card_union_le _ _
    _ ≤ 2 * M.card := by omega
