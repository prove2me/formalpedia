-- Prove2me | Theorems.hex_11.hex_db.Thm_Noba2018_Periodic_Bridges_killedMassRectangle
-- name    : Noba2018.Periodic.Bridges.killedMassRectangle
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:38:39.028278+00:00
-- url     : https://prove2.me/theorems/11dbde9d-627d-5e15-bc2b-e3e3acbd9fff
-- title:
--   Killed Mass Rectangle
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.killedMassRectangle {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → ℝ≥0∞) (hτ : Measurable τ) (q r δ : ℝ)
    (hq : 0 ≤ q) (hr : 0 < r) (hδ : 0 ≤ δ) :
    let M := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    M univ ≤ 1 ∧ Real.exp (-q*δ)*P.real {w | ENNReal.ofReal δ < τ w}*
      (1-Real.exp (-(r*δ))) ≤ M.real univ := by sorry
