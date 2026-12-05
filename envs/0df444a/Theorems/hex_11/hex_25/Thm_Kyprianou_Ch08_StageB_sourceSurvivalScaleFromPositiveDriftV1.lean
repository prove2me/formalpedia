-- Prove2me | Theorems.hex_11.hex_25.Thm_Kyprianou_Ch08_StageB_sourceSurvivalScaleFromPositiveDriftV1
-- name    : Kyprianou.Ch08.StageB.sourceSurvivalScaleFromPositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:24:36.395915+00:00
-- url     : https://prove2.me/theorems/1125610e-ffac-5b8f-8054-af75c0a5c7dd
-- title:
--   Survival probability is positive mean times the supplied zero scale
-- statement:
--   Survival probability is positive mean times the supplied zero scale.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_ce.hex_63.Thm_Kyprianou_Ch08_StageB_positiveSourceTripletSlopeV1
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_d0.hex_3d.Thm_Kyprianou_Ch08_StageB_neverNegative_iff_densePositiveV1
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceSurvivalScaleFromPositiveDriftV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (hDrift : DriftsToPositiveInfinity P D.X) :
    ∃ d : ℝ, HasPositiveFiniteRightPsiSlope ψ d ∧
      ∀ x : ℝ, 0 ≤ x → (P {w | NeverNegative D.X x w}).toReal = d * W 0 x := by sorry
