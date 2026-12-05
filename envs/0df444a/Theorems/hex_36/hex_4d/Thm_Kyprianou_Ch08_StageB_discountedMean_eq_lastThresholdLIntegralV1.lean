-- Prove2me | Theorems.hex_36.hex_4d.Thm_Kyprianou_Ch08_StageB_discountedMean_eq_lastThresholdLIntegralV1
-- name    : Kyprianou.Ch08.StageB.discountedMean_eq_lastThresholdLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:18:43.052217+00:00
-- url     : https://prove2.me/theorems/364dee3e-9edd-5266-a1e8-24b68a264c94
-- title:
--   Calendar Tonelli identity for the discounted mean of last exit
-- statement:
--   Calendar Tonelli identity for the discounted mean of last exit.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_7e.hex_3d.Thm_Kyprianou_Ch08_StageB_discountedAt_eq_posTimeThresholdLIntegralV1
import Theorems.hex_d9.hex_bd.Thm_Kyprianou_Ch08_StageB_lastExitShifted_threshold_jointMeasurableV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.discountedMean_eq_lastThresholdLIntegralV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (τ : Ω → WithTop ℝ≥0) (q : ℝ) (hq : 0 < q)
    (hThresh : MeasurableSet {p : ℝ≥0 × Ω | τ p.2 ≤ (p.1 : WithTop ℝ≥0)}) :
    Integrable (fun w => discountedAt q (τ w)) P ∧
    ENNReal.ofReal ((∫ w, discountedAt q (τ w) ∂P) / q) =
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(t : ℝ))) *
        P {w | τ w ≤ (t : WithTop ℝ≥0)} ∂positiveTimeLebesgue := by sorry
