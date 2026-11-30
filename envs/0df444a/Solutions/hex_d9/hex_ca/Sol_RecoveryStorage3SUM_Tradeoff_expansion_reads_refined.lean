-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.expansion_reads_refined
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:37:49.235236+00:00
-- url     : https://prove2.me/submissions/d6ce643c-9a83-45bf-b05f-92c63015dc19

import Mathlib

set_option autoImplicit false

theorem solution (A B : Finset ℤ) (S M : Finset (ℤ × ℤ)) (Ahat : Finset ℤ) (c : ℤ)
    (hSAB : S ⊆ A ×ˢ B) (hS : ∀ x ∈ S, x.1 ∈ Ahat) (hsplit : ∀ x ∈ S, x ∈ M ∨ x.1 + x.2 = c) :
    S.card ≤ M.card + min Ahat.card ((A ×ˢ B).filter (fun x => x.1 + x.2 = c)).card := by
  set T := S.filter (fun x => x.1 + x.2 = c) with hT
  have hsub : S ⊆ M ∪ T := by
    intro x hx
    rcases hsplit x hx with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
  have h1 : S.card ≤ M.card + T.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hTA : T.card ≤ Ahat.card := by
    apply Finset.card_le_card_of_injOn (fun x => x.1)
    · intro x hx
      exact hS x (Finset.mem_filter.mp hx).1
    · intro x hx y hy hxy
      have hx2 := (Finset.mem_filter.mp hx).2
      have hy2 := (Finset.mem_filter.mp hy).2
      simp only at hxy
      ext
      · exact hxy
      · linarith
  have hTc : T.card ≤ ((A ×ˢ B).filter (fun x => x.1 + x.2 = c)).card := by
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hSAB hx.1, hx.2⟩
  have := le_min hTA hTc
  omega
