-- Prove2me | Theorems.hex_3b.hex_fa.Thm_Kyprianou_Ch06_Bridges_tailShiftPreimageDiffEqV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPreimageDiffEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:09:31.677163+00:00
-- url     : https://prove2.me/theorems/3bfa170f-192a-5640-ac90-6966ff47e98c
-- title:
--   Tail shift preimage preserves differences
-- statement:
--   The strict-tail shift preimage preserves set differences. Supports preimage algebra for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: shift preimage differences.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftPreimageDiffEqV2
    (s : NNReal) (S T : Set (NNReal × ExcursionMarkV2)) :
    (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (S \ T)) = (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S) \ ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T))) := by sorry
