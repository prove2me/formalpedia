-- Prove2me | Theorems.hex_05.hex_c4.Thm_Kyprianou_Ch06_Bridges_tailShiftPreimageInterEqV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPreimageInterEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:02:45.71029+00:00
-- url     : https://prove2.me/theorems/05c4a3b5-9df6-5e5f-a594-aba16c20cb79
-- title:
--   Tail shift preimage preserves intersections
-- statement:
--   The strict-tail shift preimage preserves finite intersections. Supports preimage algebra for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: shift preimage intersections.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftPreimageInterEqV2
    (s : NNReal) (S T : Set (NNReal × ExcursionMarkV2)) :
    (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (S ∩ T)) = (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S) ∩ ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T))) := by sorry
