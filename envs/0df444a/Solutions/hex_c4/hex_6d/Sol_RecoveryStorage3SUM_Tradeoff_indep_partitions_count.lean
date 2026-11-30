-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.indep_partitions_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:46:55.284538+00:00
-- url     : https://prove2.me/submissions/a773a0ff-2a33-44cf-9a8c-41956183f81e

import Mathlib
set_option autoImplicit false
theorem solution {α : Type} [DecidableEq α] (S Bad : Finset α) (K : ℕ) (hB : Bad ⊆ S)
    (h : 3 * Bad.card ≤ 2 * S.card) :
    Fintype.piFinset (fun _ : Fin K => Bad) ⊆ Fintype.piFinset (fun _ : Fin K => S) ∧
    3 ^ K * (Fintype.piFinset (fun _ : Fin K => Bad)).card ≤
      2 ^ K * (Fintype.piFinset (fun _ : Fin K => S)).card := by
  refine ⟨Fintype.piFinset_subset _ _ (fun _ => hB), ?_⟩
  rw [Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left h K
