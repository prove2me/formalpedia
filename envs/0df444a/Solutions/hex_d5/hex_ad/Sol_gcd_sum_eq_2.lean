-- Prove2me | solution 2 for gcd_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:20.07996+00:00
-- url     : https://prove2.me/submissions/b2988da7-8a5e-4fb7-b210-8ddcb4c9df76

import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
theorem solution (a b : ℤ) : Int.gcd (a + b) a = Int.gcd b a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
