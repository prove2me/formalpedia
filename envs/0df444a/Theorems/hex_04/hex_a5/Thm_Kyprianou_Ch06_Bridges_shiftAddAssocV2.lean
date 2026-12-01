-- Prove2me | Theorems.hex_04.hex_a5.Thm_Kyprianou_Ch06_Bridges_shiftAddAssocV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddAssocV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:07:14.780636+00:00
-- url     : https://prove2.me/theorems/04a53c79-9178-5442-9e81-8fc6e57566fc
-- title:
--   Shift addition associates
-- statement:
--   Addition of three NNReal local-time labels associates. Gives two-step tail shift composition for Theorem 6.15.
-- source:
--   Supports strict-tail regeneration e7998f18: two-step tail shift (a+b)+c equals a+(b+c). Needed for Theorem 6.15 plan 0398e7da consistency across thresholds.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddAssocV2 (a b c : NNReal) : (a + b) + c = a + (b + c) := by sorry
