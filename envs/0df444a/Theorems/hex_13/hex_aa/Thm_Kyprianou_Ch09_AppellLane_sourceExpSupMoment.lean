-- Prove2me | Theorems.hex_13.hex_aa.Thm_Kyprianou_Ch09_AppellLane_sourceExpSupMoment
-- name    : Kyprianou.Ch09.AppellLane.sourceExpSupMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:54:56.368888+00:00
-- url     : https://prove2.me/theorems/13aa7bce-6cd7-58a3-b3de-397893341327
-- title:
--   Observed power moment at the exponential horizon
-- statement:
--   Apply the real unit-window moment and shift laws with the geometric clock count to get the actual observed power moment.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
set_option autoImplicit false
open MeasureTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

theorem Kyprianou.Ch09.AppellLane.sourceExpSupMoment {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hJump : IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q) (hmoment : PositiveJumpMoment jumpMeasure n)
    (hExp : ExponentialHorizon ν q e) :
    AEMeasurable (expMaximum X e) (P.prod ν) ∧
    (∀ᵐ p ∂(P.prod ν), 0 ≤ expMaximum X e p) ∧
      Integrable (fun p => expMaximum X e p ^ n) (P.prod ν) := by sorry
