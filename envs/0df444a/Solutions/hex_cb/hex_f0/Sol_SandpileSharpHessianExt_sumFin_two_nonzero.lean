-- Prove2me | solution 1 for SandpileSharpHessianExt.sumFin_two_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:19:57.927831+00:00
-- url     : https://prove2.me/submissions/33e4e471-4389-42ea-be96-2c773a8a4814

import Mathlib
import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem sumFin_eq_aux : ∀ (n : Nat) (f : Fin n → Int), sumFin n f = ∑ k : Fin n, f k
  | 0, f => by simp [sumFin]
  | n+1, f => by
    rw [Fin.sum_univ_castSucc, sumFin, sumFin_eq_aux n]
    rfl

theorem solution {n : Nat} (f : Fin n → Int) (i j : Fin n) (hij : i ≠ j)
    (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) : sumFin n f = f i + f j := by
  rw [sumFin_eq_aux, ← Finset.sum_pair hij]
  symm
  apply Finset.sum_subset (by simp)
  intro k _ hk
  simp at hk
  exact hf k hk.1 hk.2
