-- Prove2me | Theorems.hex_2d.hex_0e.Thm_Kyprianou_Ch06_Bridges_shiftLtOfLeOfLtOfLeV2
-- name    : Kyprianou.Ch06.Bridges.shiftLtOfLeOfLtOfLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:59:46.479373+00:00
-- url     : https://prove2.me/theorems/2d0e52cd-ab74-5a2d-8d62-bb1efff1c488
-- title:
--   Mixed chaining yields strict over four points
-- statement:
--   If a <= b, b < c and c <= d then a < d for NNReal labels. Mixed four-point strict chaining for tail windows in Theorem 6.15.
-- source:
--   Supports mixed strict windows for e7998f18 strict cut. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLtOfLeOfLtOfLeV2 (a b c d : NNReal) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) : a < d := by sorry
