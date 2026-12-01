-- Prove2me | Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:04:40.749943+00:00
-- url     : https://prove2.me/theorems/38441337-4a2b-54aa-9055-a5d99e0ddacb
-- title:
--   Tail shift map is measurable
-- statement:
--   For fixed s, the label-shift map sending (r,m) to (r-s,m) on NNReal times canonical excursion marks is measurable, as product of measurable subtraction and identity. Isolates the shift measurability used in strict-tail regeneration for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small pure-measurability step: shift map for tail configuration; prior/tail factorization and final assembly remain in parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2
    (s : NNReal) :
    Measurable (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) := by sorry
