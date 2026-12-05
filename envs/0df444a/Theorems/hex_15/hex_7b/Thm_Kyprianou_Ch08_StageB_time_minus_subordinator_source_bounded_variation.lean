-- Prove2me | Theorems.hex_15.hex_7b.Thm_Kyprianou_Ch08_StageB_time_minus_subordinator_source_bounded_variation
-- name    : Kyprianou.Ch08.StageB.time_minus_subordinator_source_bounded_variation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:11:49.52114+00:00
-- url     : https://prove2.me/theorems/157bb256-f5e3-5869-80d5-9af0803e02f0
-- title:
--   Actual bounded-variation model of unit time minus a subordinator
-- statement:
--   The unit-time difference of a zero-Gaussian subordinator having finite truncated first jump moment is a bounded-variation spectrally negative source, provided its paths are not almost surely nonincreasing.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_79.hex_f9.Thm_Kyprianou_Ch08_StageB_time_minus_levy_clock_is_levy
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Kyprianou.Ch01 Kyprianou.Ch06 Kyprianou.Ch08

/-- The actual unit-time minus finite-variation subordinator path
forms a spectrally negative source model with bounded variation. -/

theorem Kyprianou.Ch08.StageB.time_minus_subordinator_source_bounded_variation {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : ℝ≥0 → Ω → ℝ)
    (hS : IsLevyProcess S P) (hM : ∀ t, Measurable (S t))
    (b : ℝ) (ν : Measure ℝ) (hT : IsLevyKhintchineTriplet P S b 0 ν)
    (hνpos : ν (Iio (0 : ℝ)) = 0)
    (hsmall : IntegrableOn (fun x : ℝ => min 1 |x|) (Ioi 0) ν)
    (hNot : ¬ (∀ᵐ w ∂P, Antitone (fun (t : ℝ≥0) => (t : ℝ) - S t w))) :
    ∃ D : SpectrallyNegativeModel Ω P,
      D.X = (fun (t : ℝ≥0) w => (t : ℝ) - S t w) ∧
      HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure := by sorry
