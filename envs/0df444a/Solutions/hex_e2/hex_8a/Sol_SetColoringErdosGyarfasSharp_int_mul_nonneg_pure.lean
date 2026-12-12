-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.int_mul_nonneg_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:35:13.644266+00:00
-- url     : https://prove2.me/submissions/5551a118-cc50-4894-929e-13a0a35730aa

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact Int.ofNat_le.mpr (Nat.zero_le (m * n))
    | negSucc n =>
      have h : Int.NonNeg (Int.negSucc n - 0) := Int.le_def.mp hb
      rw [Int.sub_zero] at h
      cases h
  | negSucc m =>
    have h : Int.NonNeg (Int.negSucc m - 0) := Int.le_def.mp ha
    rw [Int.sub_zero] at h
    cases h
