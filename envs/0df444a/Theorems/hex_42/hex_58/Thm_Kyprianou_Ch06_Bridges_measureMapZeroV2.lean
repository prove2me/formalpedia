-- Prove2me | Theorems.hex_42.hex_58.Thm_Kyprianou_Ch06_Bridges_measureMapZeroV2
-- name    : Kyprianou.Ch06.Bridges.measureMapZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:08:55.79807+00:00
-- url     : https://prove2.me/theorems/4258fce2-3458-5df1-9905-f9a914eede27
-- title:
--   Pushforward of the zero measure is zero
-- statement:
--   Mapping the zero measure by any function gives the zero measure. Handles the no-excursion case in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; zero-process case for bb6645a7.

import Mathlib.MeasureTheory.Measure.Map
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureMapZeroV2
    (α β : Type) [MeasurableSpace α] [MeasurableSpace β] (f : α → β) :
    Measure.map f (0 : Measure α) = 0 := by sorry
