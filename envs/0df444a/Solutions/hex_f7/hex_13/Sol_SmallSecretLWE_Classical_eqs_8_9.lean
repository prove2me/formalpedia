-- Prove2me | solution 1 for SmallSecretLWE.Classical.eqs_8_9
-- status  : ACCEPTED   (disprove)
-- author  : @axhoover
-- created : 2026-12-08T00:35:35.994649+00:00
-- url     : https://prove2.me/submissions/b94ef1ae-b19d-4e11-b377-0ef5fb3b843b

import Mathlib
import Definitions.hex_c1.hex_09.Def_SmallSecretLWE_Classical_Kikuchi

open SmallSecretLWE.Classical

theorem solution : ¬ (∀ (n l k q : ℕ) (hq : 0 < q),
    ((k + 1) / 2 ≤ l → l + k / 2 ≤ n →
      (2 : ℝ) ^ ((k : ℤ) - 1) / ((k : ℝ) + 1) * ((n - k).choose (l - (k + 1) / 2) : ℝ) *
          ((q : ℝ) - 1) ^ (l - k / 2) ≤ theta n l k q) ∧
    (k ≤ l → l ≤ n →
      (2 : ℝ) ^ (1 - (k : ℤ)) * ((n - k).choose (l - k) : ℝ) * ((q : ℝ) - 1) ^ l ≤
        theta n l k q)) := by
  intro h
  have h1 := (h 2 1 1 2 (by norm_num)).1 (by norm_num) (by norm_num)
  have ht : theta 2 1 1 2 = 0 := by
    simp [theta, Finset.sum_range_succ]
  rw [ht] at h1
  norm_num at h1
