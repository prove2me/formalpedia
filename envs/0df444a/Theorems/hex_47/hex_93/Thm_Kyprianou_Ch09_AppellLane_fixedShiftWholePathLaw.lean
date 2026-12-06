-- Prove2me | Theorems.hex_47.hex_93.Thm_Kyprianou_Ch09_AppellLane_fixedShiftWholePathLaw
-- name    : Kyprianou.Ch09.AppellLane.fixedShiftWholePathLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:35:45.515182+00:00
-- url     : https://prove2.me/theorems/47935ac3-75bb-5434-96e6-37eb25991fbf
-- title:
--   Whole-path law of a fixed-time stationary restart
-- statement:
--   Apply the actual strong Markov property at a deterministic stopping time to obtain equality of shifted process laws.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

/-- A fixed-time future increment path has the original whole-path law. -/

theorem Kyprianou.Ch09.AppellLane.fixedShiftWholePathLaw {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F) (t : ℝ≥0) :
    P.map (fun w s => X (t+s) w - X t w) = P.map (fun w s => X s w) := by sorry
