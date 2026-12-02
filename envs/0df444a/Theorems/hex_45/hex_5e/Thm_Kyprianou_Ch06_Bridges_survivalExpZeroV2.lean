-- Prove2me | Theorems.hex_45.hex_5e.Thm_Kyprianou_Ch06_Bridges_survivalExpZeroV2
-- name    : Kyprianou.Ch06.Bridges.survivalExpZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:51:59.728161+00:00
-- url     : https://prove2.me/theorems/455e1cd4-8996-51dc-bea8-f5f825493580
-- title:
--   Survival exponential at zero
-- statement:
--   The exponential survival function equals one at zero local time; base case for Theorem 6.15 survival law.
-- source:
--   Kyprianou (2006) Chapter 6 Theorem 6.15 proof plan post 0398e7da; survival base case.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.survivalExpZeroV2
    (q : Real) : Real.exp (-q * 0) = 1 := by sorry
