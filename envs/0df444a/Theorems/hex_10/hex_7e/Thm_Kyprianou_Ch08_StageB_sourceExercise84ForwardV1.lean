-- Prove2me | Theorems.hex_10.hex_7e.Thm_Kyprianou_Ch08_StageB_sourceExercise84ForwardV1
-- name    : Kyprianou.Ch08.StageB.sourceExercise84ForwardV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:07:21.028886+00:00
-- url     : https://prove2.me/theorems/107ecd28-a7cb-5381-a07a-0ffd3a10fd6f
-- title:
--   The zero-discount scale is C¹ for an atomless bounded-variation jump law
-- statement:
--   For a spectrally negative bounded-variation source that drifts to positive infinity, absence of atoms in the negative jump law implies that its zero-discount scale function is continuously differentiable at positive levels.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_9d.hex_8e.Thm_Kyprianou_Ch08_StageB_sourceBVStrictlySubcriticalTailV1
import Theorems.hex_1c.hex_2c.Thm_Kyprianou_Ch08_StageB_part_exercise8_3_ii_v3
import Theorems.hex_18.hex_a4.Thm_Kyprianou_Ch08_StageB_negativeTailContinuousIffAtomlessV1
import Theorems.hex_ee.hex_60.Thm_Kyprianou_Ch08_StageB_contDiffOneOfContinuousSubcriticalRenewalV1
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceExercise84ForwardV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (hup : DriftsToPositiveInfinity P D.X)
    (hatom : HasAtomlessNegativeLevyMeasure D.triplet.levyMeasure) :
    ContDiffOn ℝ 1 (W 0) (Ioi (0 : ℝ)) := by sorry
