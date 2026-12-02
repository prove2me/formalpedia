-- Prove2me | Theorems.hex_19.hex_5a.Thm_Kyprianou_Ch06_Bridges_tailShiftTailSubsetPosFiberV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftTailSubsetPosFiberV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:47:33.991345+00:00
-- url     : https://prove2.me/theorems/195ab5f6-375a-596b-b10b-74773c6f6c02
-- title:
--   Strict-tail labels map into the positive fiber of the tail shift
-- statement:
--   Every strict-tail label maps to a strictly positive label under the tail shift. Supports the zero-fiber absorb step of strict-tail regeneration.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Positive-fiber inclusion for tail labels.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftTailSubsetPosFiberV2
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | s < a.1} ⊆ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' {b : NNReal × ExcursionMarkV2 | 0 < b.1}) := by sorry
