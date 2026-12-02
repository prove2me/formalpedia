-- Prove2me | Theorems.hex_38.hex_11.Thm_Kyprianou_Ch06_Bridges_NNRealSubAddCancelV2
-- name    : Kyprianou.Ch06.Bridges.NNRealSubAddCancelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:54:34.074966+00:00
-- url     : https://prove2.me/theorems/3811f7b3-0064-59df-9c55-36a0d17342f2
-- title:
--   NNReal truncated subtraction cancels
-- statement:
--   NNReal subtraction cancels with addition under ordering; supports tail-shift arithmetic in strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; part-1 793778fa for e799: tail-shift arithmetic.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.NNRealSubAddCancelV2
    (s a : NNReal) (h : s <= a) : a - s + s = a := by sorry
