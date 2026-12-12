-- Prove2me | solution 1 for Helfgott.nonprime_small_kernel_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T08:22:27.525539+00:00
-- url     : https://prove2.me/submissions/5d673312-f0cf-4ff8-9418-3fbaf884cae4

import Mathlib
import Definitions.hex_fd.hex_53.Def_V2T63f_SmallNonprime

open Finset
open scoped ArithmeticFunction.vonMangoldt

theorem solution (n : ℕ) (h1 : 1 ≤ n) (h : n ≤ 10 ^ 6) :
    ∑ m ∈ Finset.Icc 1 n, (if m.Prime then 0 else (ArithmeticFunction.vonMangoldt m : ℝ)) <
      1.4262 * Real.sqrt n :=
  TernaryGoldbach.Prelim.SmallNP.nonprime_small_kernel n h1 h
