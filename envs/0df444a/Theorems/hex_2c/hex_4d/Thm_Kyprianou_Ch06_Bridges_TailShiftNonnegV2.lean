-- Prove2me | Theorems.hex_2c.hex_4d.Thm_Kyprianou_Ch06_Bridges_TailShiftNonnegV2
-- name    : Kyprianou.Ch06.Bridges.TailShiftNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:11:19.208161+00:00
-- url     : https://prove2.me/theorems/2c4d50df-77b9-56c3-a445-639d91ea5ffa
-- title:
--   Shifted labels stay nonnegative
-- statement:
--   Shifted local-time labels stay nonnegative; supports shifted tail well-definedness for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: shift nonnegativity.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailShiftNonnegV2
    (a s : NNReal) : 0 ≤ a - s := by sorry
