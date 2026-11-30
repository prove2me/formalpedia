-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.z_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:22:16.951191+00:00
-- url     : https://prove2.me/submissions/906297c7-ae99-404c-abea-15983e7f4e51

import Mathlib
set_option autoImplicit false
theorem solution (Q M out : Finset (ℤ × ℤ)) (Cs : Finset ℤ) (c : ℤ) :
    (Q.filter (fun x => x.1 + x.2 = c)).card ≤
      Q.card - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card ∧
    ((out = M) → (∀ x ∈ Q, x.1 + x.2 ∉ Cs → x ∈ M) →
      (∀ x ∈ Q, x.1 + x.2 ∈ Cs → x.1 + x.2 = c) →
      Q.card - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card =
        (Q.filter (fun x => x.1 + x.2 = c)).card) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Q) (fun x : ℤ × ℤ => x.1 + x.2 = c)
  have hsub : (out ∩ Q).filter (fun x => x.1 + x.2 ≠ c) ⊆
      Q.filter (fun x => ¬ (x.1 + x.2 = c)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_inter] at hx ⊢
    exact ⟨hx.1.2, hx.2⟩
  have hle := Finset.card_le_card hsub
  refine ⟨by omega, ?_⟩
  intro hout hM hclean
  have heq : (out ∩ Q).filter (fun x => x.1 + x.2 ≠ c) =
      Q.filter (fun x => ¬ (x.1 + x.2 = c)) := by
    apply Finset.Subset.antisymm hsub
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_inter] at hx ⊢
    refine ⟨⟨?_, hx.1⟩, hx.2⟩
    rw [hout]
    exact hM x hx.1 (fun hs => hx.2 (hclean x hx.1 hs))
  rw [heq]
  omega
