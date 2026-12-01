-- Prove2me | Theorems.hex_3e.hex_fe.Thm_Kyprianou_Ch06_Bridges_shiftSubAddV2
-- name    : Kyprianou.Ch06.Bridges.shiftSubAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:07:36.980787+00:00
-- url     : https://prove2.me/theorems/3efe097b-94b4-56c5-a405-873fcb392b36
-- title:
--   Shift subtraction commutes to recover point
-- statement:
--   Truncated subtraction followed by addition recovers the point; commuted form of shift cancellation for tail-shift inversion.
-- source:
--   Supports Theorem 6.15 strict-tail shift inversion from proved shiftAddSubCancelV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_e2.hex_b6.Thm_Kyprianou_Ch06_Bridges_shiftAddSubCancelV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.shiftSubAddV2 (s a : NNReal) (h : s ≤ a) : (a - s) + s = a := by sorry
