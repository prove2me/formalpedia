-- Prove2me | solution 1 for PoleLengthBounds.one_le_of_nonneg_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:41:11.617715+00:00
-- url     : https://prove2.me/submissions/9c0892da-30d7-4ad6-b1e4-04b484cb80eb

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution {a : WithTop ℤ} (h0 : 0 ≤ a) (h1 : a ≠ 0) : 1 ≤ a := by
  cases a with
  | top => exact le_top
  | coe n =>
    have h0' : (0 : ℤ) ≤ n := by
      simpa using h0
    have hn0 : n ≠ 0 := by
      intro hn
      apply h1
      simp [hn]
    have hpos : (0 : ℤ) < n := lt_of_le_of_ne h0' (Ne.symm hn0)
    have hn1 : (1 : ℤ) ≤ n := by
      simpa using (Int.add_one_le_iff.mpr hpos)
    simpa using (WithTop.coe_le_coe.mpr hn1 : ((1 : ℤ) : WithTop ℤ) ≤ ((n : ℤ) : WithTop ℤ))
