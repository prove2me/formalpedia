-- Prove2me | Theorems.hex_45.hex_27.Thm_Kyprianou_Ch06_Bridges_tailShiftPosV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:24:09.806373+00:00
-- url     : https://prove2.me/theorems/4527a4c6-ccb3-59d0-8d09-2a81667c8e20
-- title:
--   Tail shift of a surviving label stays positive
-- statement:
--   If a mark label exceeds the local-time cut, the shifted residual label is positive. Used to keep tail-shifted excursion points in the positive half-line for Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: strict-tail regeneration shifts labels r -> r-s on r>s; positivity is needed for the tail configuration. Small step toward e7998f18.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
set_option autoImplicit false
open scoped NNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailShiftPosV2 (s : NNReal) (a : NNReal × Kyprianou.Ch06.ExcursionMarkV2) (h : s < a.1) : 0 < a.1 - s := by sorry
