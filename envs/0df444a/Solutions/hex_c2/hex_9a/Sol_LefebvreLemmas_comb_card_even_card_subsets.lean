-- Prove2me | solution 1 for LefebvreLemmas.comb_card_even_card_subsets
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:37:10.103647+00:00
-- url     : https://prove2.me/submissions/b27016f5-0313-41ec-8632-b22d45aa0f45

import Mathlib

set_option autoImplicit false

private def toggle (n : ℕ) (s : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  if (0 : Fin (n + 1)) ∈ s then s.erase 0 else insert 0 s

private lemma toggle_toggle (n : ℕ) (s : Finset (Fin (n + 1))) : toggle n (toggle n s) = s := by
  unfold toggle
  by_cases h : (0 : Fin (n + 1)) ∈ s
  · simp [h, Finset.insert_erase h]
  · simp [h, Finset.erase_insert h]

private lemma toggle_parity (n : ℕ) (s : Finset (Fin (n + 1))) :
    (Even (toggle n s).card ↔ ¬ Even s.card) := by
  unfold toggle
  by_cases h : (0 : Fin (n + 1)) ∈ s
  · have hpos : 0 < s.card := Finset.card_pos.mpr ⟨0, h⟩
    rw [if_pos h, Finset.card_erase_of_mem h, Nat.even_iff, Nat.even_iff]
    omega
  · rw [if_neg h, Finset.card_insert_of_notMem h, Nat.even_iff, Nat.even_iff]
    omega

theorem solution (n : ℕ) :
    (Finset.univ.filter (fun s : Finset (Fin (n + 1)) => Even s.card)).card = 2 ^ n := by
  have hbij : (Finset.univ.filter (fun s : Finset (Fin (n + 1)) => Even s.card)).card
      = (Finset.univ.filter (fun s : Finset (Fin (n + 1)) => ¬ Even s.card)).card := by
    refine Finset.card_nbij' (toggle n) (toggle n) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      rwa [toggle_parity, not_not]
    · intro s hs
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      rwa [toggle_parity]
    · intro s _
      exact toggle_toggle n s
    · intro s _
      exact toggle_toggle n s
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin (n + 1))))) (fun s => Even s.card)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, pow_succ] at htot
  omega
