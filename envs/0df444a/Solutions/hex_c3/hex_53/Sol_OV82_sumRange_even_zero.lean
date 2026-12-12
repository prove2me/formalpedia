-- Prove2me | solution 1 for OV82.sumRange_even_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:42:14.850821+00:00
-- url     : https://prove2.me/submissions/e11b2357-5982-49a2-a3ac-2c97e35b5fa1

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Lucas
import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (f : Nat → Int) (m : Nat)
    (h : ∀ k, k ≤ m → f k % 2 = 0) : sumRange f m % 2 = 0 := by
  induction m with
  | zero => simpa [sumRange] using h 0 le_rfl
  | succ m ih =>
    have := ih (fun k hk => h k (by omega))
    have h2 := h (m+1) le_rfl
    simp only [sumRange]; omega
