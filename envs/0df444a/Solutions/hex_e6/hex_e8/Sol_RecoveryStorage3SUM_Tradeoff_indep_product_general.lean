-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.indep_product_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:45:25.612181+00:00
-- url     : https://prove2.me/submissions/db7092f9-2456-4c46-9dab-37d76bd52b3b

import Mathlib

set_option autoImplicit false

theorem solution {α : Type} [DecidableEq α] (K a b : ℕ) (S Bad : Fin K → Finset α)
    (hB : ∀ k, Bad k ⊆ S k) (h : ∀ k, b * (Bad k).card ≤ a * (S k).card) :
    Fintype.piFinset Bad ⊆ Fintype.piFinset S ∧
      b ^ K * (Fintype.piFinset Bad).card ≤ a ^ K * (Fintype.piFinset S).card := by
  refine ⟨Fintype.piFinset_subset _ _ hB, ?_⟩
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  have e1 : b ^ K * ∏ k, (Bad k).card = ∏ k, b * (Bad k).card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e2 : a ^ K * ∏ k, (S k).card = ∏ k, a * (S k).card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e1, e2]
  exact Finset.prod_le_prod' (fun k _ => h k)
