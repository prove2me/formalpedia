-- Prove2me | Theorems.hex_25.hex_0b.Thm_Kyprianou_Ch08_StageB_aemeasurable_strict_upper_clock_of_right_continuous
-- name    : Kyprianou.Ch08.StageB.aemeasurable_strict_upper_clock_of_right_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:48:30.73533+00:00
-- url     : https://prove2.me/theorems/250b468f-6dd5-5751-ab89-13f0f66481b7
-- title:
--   Strict upper clock for measurable right-continuous paths
-- statement:
--   The strict upper passage clock of a coordinatewise measurable real process with almost surely right-continuous paths is almost-everywhere measurable.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Bases

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.aemeasurable_strict_upper_clock_of_right_continuous {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (a : ℝ)
    (hM : ∀ t, Measurable (X t))
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) :
    AEMeasurable (tauPlus X a) P := by sorry
