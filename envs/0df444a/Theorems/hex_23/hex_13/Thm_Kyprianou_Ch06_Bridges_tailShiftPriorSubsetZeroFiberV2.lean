-- Prove2me | Theorems.hex_23.hex_13.Thm_Kyprianou_Ch06_Bridges_tailShiftPriorSubsetZeroFiberV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPriorSubsetZeroFiberV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:47:32.24003+00:00
-- url     : https://prove2.me/theorems/2313a352-75bc-5f8b-b21c-fd71918ff1a4
-- title:
--   Prior labels map into the zero fiber of the tail shift
-- statement:
--   Every prior label maps to zero under the strict-tail shift, so the prior set sits inside the zero-fiber preimage. Supports the zero-fiber absorb step of strict-tail regeneration.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Zero-fiber inclusion for prior labels.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftPriorSubsetZeroFiberV2
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' {b : NNReal × ExcursionMarkV2 | b.1 = 0}) := by sorry
