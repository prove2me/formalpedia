-- Prove2me | Theorems.hex_13.hex_95.Thm_Kyprianou_Ch06_Bridges_shiftLeOfLtV2
-- name    : Kyprianou.Ch06.Bridges.shiftLeOfLtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:20:19.399158+00:00
-- url     : https://prove2.me/theorems/13959234-8131-5cc1-bcec-ad101181808b
-- title:
--   Strict implies weak label order
-- statement:
--   If a < b then a <= b for NNReal labels. Transfers strict tail {s < a} to weak survival in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: s < a implies s <= a for prior/tail cut. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLeOfLtV2 (a b : NNReal) (h : a < b) : a ≤ b := by sorry
