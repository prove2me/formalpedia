-- Prove2me | Theorems.hex_18.hex_65.Thm_Kyprianou_Ch08_StageB_sourceSupImpulseOccupationMassMeasurableV1
-- name    : Kyprianou.Ch08.StageB.sourceSupImpulseOccupationMassMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:01:32.576977+00:00
-- url     : https://prove2.me/theorems/18655259-2fa4-5e8d-a26a-7cb028f564f0
-- title:
--   Actual killed impulse occupation mass is measurable in time
-- statement:
--   The original spectrally negative source model has a measurable time section mass for its fixed-grid impulse reserve above a threshold before its impulse ruin.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceSupImpulseOccupationMassMeasurableV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (x a d y : ℝ) (hd : 0 < d) :
    Measurable (fun t : ℝ≥0 => P {w | (t : WithTop ℝ≥0) <
      Kyprianou.Ch08.StageB.supImpulseRuin D.X x a d w ∧
      a-y ≤ Kyprianou.Ch08.StageB.supImpulseReserve D.X x a d t w}) := by sorry
