-- Prove2me | solution 1 for ElliottHalberstam.abel_count
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:02.370049+00:00
-- url     : https://prove2.me/submissions/ce8c1e33-05f4-4560-9c71-727f1c40f778

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem sum_Ioc_zero_succ (g : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Ioc 0 (N + 1), g m = ∑ m ∈ Ioc 0 N, g m + g (N + 1) := by
  have : Ioc 0 (N + 1) = insert (N + 1) (Ioc 0 N) := by ext m; simp; omega
  rw [this, sum_insert (by simp), add_comm]

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution (f : ℕ → ℝ) (hf : f 1 = 0) {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Ioc 0 N, f m = (∑ m ∈ Ioc 0 N, f m * Real.log m) / Real.log N +
      ∑ n ∈ Ico 2 N, (∑ m ∈ Ioc 0 n, f m * Real.log m) *
        (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have : Ioc 0 2 = {1, 2} := by decide
    rw [this]
    simp [hf, h2]
  | succ N hN ih =>
    have h1 : Real.log N ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
    have h2 : Real.log ((N + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < N + 1))).ne'
    rw [sum_Ioc_zero_succ, sum_Ico_succ_top hN, ih, sum_Ioc_zero_succ]
    field_simp
    ring
