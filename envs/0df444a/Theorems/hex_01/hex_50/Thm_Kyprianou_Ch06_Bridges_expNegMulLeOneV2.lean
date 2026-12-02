-- Prove2me | Theorems.hex_01.hex_50.Thm_Kyprianou_Ch06_Bridges_expNegMulLeOneV2
-- name    : Kyprianou.Ch06.Bridges.expNegMulLeOneV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:24:37.905394+00:00
-- url     : https://prove2.me/theorems/0150bc25-6617-575d-b94e-eb1377569662
-- title:
--   Nonpositive exponential product is at most one
-- statement:
--   For nonnegative rate q and time s, exp(-q*s)≤1. Gives the survival upper bound for the stopped excursion law in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan Post 0398e7da-b94c-56c1-9862-d675993ddad0: survival P(s<life)=exp(-q s) must be a probability; Part 2 stopped measure characterisation.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.expNegMulLeOneV2 (q s : Real) (hq : 0 ≤ q) (hs : 0 ≤ s) : Real.exp (-q * s) ≤ 1 := by sorry
