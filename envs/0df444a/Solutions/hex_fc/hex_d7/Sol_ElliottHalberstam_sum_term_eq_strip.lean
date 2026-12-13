-- Prove2me | solution 1 for ElliottHalberstam.sum_term_eq_strip
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:13:03.842463+00:00
-- url     : https://prove2.me/submissions/8d5442e8-9034-40c5-a410-aa8ddc45de48

import Mathlib
import Definitions.hex_64.hex_4b.Def_EH_LFunctionStrip

section
open Finset

namespace ElliottHalberstam

/-- Summation by parts. -/
theorem sum_mul_eq_abel (c g : ℕ → ℂ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Ico a b, c n * g n = (∑ n ∈ Ico a b, c n) * g b
      - ∑ n ∈ Ico a b, (∑ m ∈ Ico a (n + 1), c m) * (g (n + 1) - g n) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    simp only [sum_Ico_succ_top hab, ih]
    ring

section Periodic

variable {q : ℕ} [NeZero q]

end Periodic

section Main

variable {q : ℕ} [NeZero q]

end Main

end ElliottHalberstam
end

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
omit [NeZero q] in
theorem solution (Φ : ZMod q → ℂ) (s : ℂ) (N : ℕ) :
    ∑ n ∈ range (N + 1), LSeries.term (fun n ↦ Φ (n : ZMod q)) s n
      = periodicSum Φ N * ((N + 1 : ℕ) : ℂ) ^ (-s)
        + ∑ k ∈ range N, periodicSum Φ (k + 1) * cpowDiff (k + 1) s := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), LSeries.term_zero, zero_add]
  have h1 : ∑ n ∈ Ico (0 + 1) (N + 1), LSeries.term (fun n ↦ Φ (n : ZMod q)) s n
      = ∑ n ∈ Ico 1 (N + 1), Φ (n : ZMod q) * (n : ℂ) ^ (-s) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [LSeries.term_of_ne_zero (by have := (mem_Ico.mp hn).1; omega), Complex.cpow_neg,
      div_eq_mul_inv]
  rw [h1, sum_mul_eq_abel (fun n ↦ Φ (n : ZMod q)) (fun n : ℕ ↦ (n : ℂ) ^ (-s)) 1 (N + 1)
    (by omega), sub_eq_add_neg]
  congr 1
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [periodicSum, cpowDiff, add_comm 1 k]
  ring
