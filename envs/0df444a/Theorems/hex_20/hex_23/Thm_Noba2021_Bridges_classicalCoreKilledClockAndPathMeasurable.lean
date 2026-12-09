-- Prove2me | Theorems.hex_20.hex_23.Thm_Noba2021_Bridges_classicalCoreKilledClockAndPathMeasurable
-- name    : Noba2021.Bridges.classicalCoreKilledClockAndPathMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:08:31.232358+00:00
-- url     : https://prove2.me/theorems/20236cc9-f416-5332-84f9-551fd9b63e43
-- title:
--   Classical negative-core joint path and strict exit clock are measurable
-- statement:
--   Use the rational crossing representatives on the right-continuous paths and the measurable càdlàg evaluation map.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_e7.hex_6f.Thm_Noba2021_Bridges_rawStrictPassageClockStopping
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.classicalCoreKilledClockAndPathMeasurable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (a x : ℝ) :
    let X := shifted L.X x
    Measurable (fun p : ℝ≥0×Ω => X p.1 p.2) ∧
    Measurable (fun ω => (min (tauMinus X 0 ω) (tauPlus X a ω):ℝ≥0∞)) := by sorry
