-- Prove2me | solution 1 for AbelianRamsey.sum_blocks_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:21:15.463268+00:00
-- url     : https://prove2.me/submissions/4f4a3925-cc97-4ff4-9894-71554a480924

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E
import Theorems.hex_1e.hex_2b.Thm_AbelianRamsey_prefix_mono

open AbelianRamsey

theorem solution {S : Nat → Nat} (hS : IsBinaryPrefix S) (i m : Nat) :
    ∀ k, (List.range k).foldl (fun acc j => acc + blockWt S (i + j * m) m) 0 =
      S (i + k * m) - S i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    unfold blockWt
    have h1 : S i ≤ S (i + k * m) := prefix_mono hS _ _ (Nat.le_add_right _ _)
    have h2 : S (i + k * m) ≤ S (i + (k + 1) * m) := by
      have : i + k * m ≤ i + (k + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact prefix_mono hS _ _ this
    have h3 : i + k * m + m = i + (k + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [h3]
    omega
