-- Prove2me | Theorems.hex_46.hex_7d.Thm_Kyprianou_Ch06_Bridges_coeLtTopV2
-- name    : Kyprianou.Ch06.Bridges.coeLtTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:33:17.32248+00:00
-- url     : https://prove2.me/theorems/467d1629-a0dc-59c7-b031-4659a9e56376
-- title:
--   Finite labels are below top
-- statement:
--   Every finite NNReal label coerced to WithTop is below top. Needed for the infinite-lifetime tail case in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, infinite-lifetime case for canonicalExcursionStrictTailRegenerationV2.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.coeLtTopV2
    (s : NNReal) : (s : WithTop NNReal) < ⊤ := by sorry
