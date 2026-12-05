-- Prove2me | Theorems.hex_20.hex_6e.Thm_Kyprianou_Ch08_StageB_sourceReflectedOriginCdfAtProbabilityClockV1
-- name    : Kyprianou.Ch08.StageB.sourceReflectedOriginCdfAtProbabilityClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:47:32.511351+00:00
-- url     : https://prove2.me/theorems/206efb36-6965-56a7-b322-126569ca34dc
-- title:
--   Reflected process from the origin at a normalized discount clock
-- statement:
--   At a probability clock with calendar-time density q exp(-qt), the infimum-reflected process from zero has exponential cumulative distribution with rate Phi(q).
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_5a.hex_d4.Thm_Kyprianou_Ch08_StageB_strictUpperClockMeasurableV1
import Theorems.hex_a8.hex_4e.Thm_Kyprianou_Ch08_StageB_sourceReflectedOriginCdfSqueezeV1
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_36.hex_4d.Thm_Kyprianou_Ch08_StageB_discountedMean_eq_lastThresholdLIntegralV1
import Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
import Theorems.hex_61.hex_bf.Thm_Kyprianou_Ch08_StageB_weightedAtomlessThresholdStrictV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceReflectedOriginCdfAtProbabilityClockV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q : ℝ) (hq : 0 < q) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : ∀ g : ℝ≥0 → ℝ≥0∞, Measurable g →
      (∫⁻ t, g t ∂ν) = ENNReal.ofReal q * ∫⁻ t : ℝ≥0,
        ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * g t ∂positiveTimeLebesgue)
    (y : ℝ) (hy : 0 ≤ y) :
    (∫⁻ t, P {ω | reflectAtInf D.X 0 t ω ≤ y} ∂ν) =
      ENNReal.ofReal (1 - Real.exp (-Phi ψ q * y)) := by sorry
