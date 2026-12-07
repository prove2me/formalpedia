-- Prove2me | Theorems.hex_41.hex_0d.Thm_Kyprianou_Ch10_Exercise102Repair_levy_conditioned_measure_sigma_finite
-- name    : Kyprianou.Ch10.Exercise102Repair.levy_conditioned_measure_sigma_finite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:39:37.869084+00:00
-- url     : https://prove2.me/theorems/410d75cf-a0b5-5465-9f85-623b124764fe
-- title:
--   A conditioned Lévy law is sigma finite
-- statement:
--   A countable exhaustion by upper bounds on the observed height at time one bounds the conditioning density on each set.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)

theorem Kyprianou.Ch10.Exercise102Repair.levy_conditioned_measure_sigma_finite {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsLevyConditioning X x C) : SigmaFinite C.tilted := by sorry
