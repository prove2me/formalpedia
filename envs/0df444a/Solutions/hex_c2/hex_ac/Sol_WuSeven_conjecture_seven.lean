-- Prove2me | solution 1 for WuSeven.conjecture_seven
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T13:09:15.68767+00:00
-- url     : https://prove2.me/submissions/fa477159-f57b-46c2-aadf-216d91fbde3f

import Mathlib.Data.Nat.Prime.Basic
import Theorems.hex_ad.hex_61.Thm_WuSeven_exact_minFac

theorem solution (n : ℕ) (hn : n % 29 ≠ 19) :
    (2 ^ (2 ^ (300 * n + 68) + 2) + 3 : ℕ).minFac = 2251 :=
  (WuSeven.exact_minFac n).trans (if_neg hn)
