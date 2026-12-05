-- Prove2me | Theorems.hex_07.hex_c4.Thm_Kyprianou_Ch08_StageB_avramBarrierJointPayoff_eq_reflectedSupJointPayoff
-- name    : Kyprianou.Ch08.StageB.avramBarrierJointPayoff_eq_reflectedSupJointPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T10:50:25.479919+00:00
-- url     : https://prove2.me/theorems/07c43d1d-4561-5ef9-8b6b-b1d0e9286abd
-- title:
--   Avram stopped surplus representation of the Chapter 8 joint payoff
-- statement:
--   The Chapter 8 discounted drawdown and overshoot payoff agrees pathwise with the Avram barrier-controlled surplus payoff at ruin, multiplied by the exponential factor for the barrier. Both sides are zero on infinite exit times.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes with Applications (2006), Chapter 8, Theorem 8.10(i) (supporting lemma).

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_75.hex_e2.Thm_Kyprianou_Ch08_StageB_avramBarrierReserveAndRuin_eq_reflectedSupExit

open MeasureTheory Set
open scoped NNReal ENNReal

open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- Transform the exact Chapter 8 joint terminal payoff into the stopped Avram
    controlled-surplus exponential payoff. No moment or optional stopping assumption
    is used in this pathwise identity. -/

theorem Kyprianou.Ch08.StageB.avramBarrierJointPayoff_eq_reflectedSupJointPayoff {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ}
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (q θ x a : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (ω : Ω) :
    reflectedSupJointPayoff A.X q θ x a ω =
      Real.exp (-θ * a) *
        (match (AvramDividend.Classical.ruinTime A (a - x)
            (AvramDividend.Classical.barrierStrategy A (a - x) a) ω : WithTop ℝ≥0) with
        | ⊤ => 0
        | (t : ℝ≥0) =>
            Real.exp (-q * (t : ℝ) + θ * AvramDividend.Classical.riskProcess A (a - x)
              (AvramDividend.Classical.barrierStrategy A (a - x) a) t ω)) := by sorry
