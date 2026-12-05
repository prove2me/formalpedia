-- Prove2me | Theorems.hex_34.hex_c3.Thm_Kyprianou_Ch08_StageB_finiteSumSpectrallyNegativeBVLevyMeasuresV1
-- name    : Kyprianou.Ch08.StageB.finiteSumSpectrallyNegativeBVLevyMeasuresV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:17:28.348856+00:00
-- url     : https://prove2.me/theorems/34c3e94e-ac45-57b8-a2f3-2c4d64e5dc69
-- title:
--   Finite sums of bounded-variation spectrally negative Lévy measures
-- statement:
--   The sum of finitely many negative-supported Lévy measures with finite small-jump variation stays a Lévy measure with finite small-jump variation.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.finiteSumSpectrallyNegativeBVLevyMeasuresV1 (n : ℕ) (T : Fin n → LevyKhintchineTriple)
    (hneg : ∀ i, (T i).levyMeasure (Ici (0 : ℝ)) = 0)
    (hBV : ∀ i, HasBoundedVariationTriplet ((T i).gaussianVariance : ℝ) (T i).levyMeasure) :
    let ν := ∑ i : Fin n, (T i).levyMeasure
    IsLevyMeasure ν ∧ ν (Ici (0 : ℝ)) = 0 ∧
      HasBoundedVariationTriplet (∑ i : Fin n, ((T i).gaussianVariance : ℝ)) ν := by sorry
