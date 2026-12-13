-- Prove2me | solution 1 for ElliottHalberstam.abel_log
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:02.736762+00:00
-- url     : https://prove2.me/submissions/88128ec1-a81c-448a-b274-417e31b44365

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
    ∑ m ∈ Ioc 0 N, f m * Real.log m = (∑ m ∈ Ioc 0 N, f m) * Real.log N -
      ∑ n ∈ Ico 2 N, (∑ m ∈ Ioc 0 n, f m) *
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have : Ioc 0 2 = {1, 2} := by decide
    rw [this]
    simp [hf]
  | succ N hN ih =>
    rw [sum_Ioc_zero_succ, sum_Ico_succ_top hN, ih, sum_Ioc_zero_succ]
    ring
