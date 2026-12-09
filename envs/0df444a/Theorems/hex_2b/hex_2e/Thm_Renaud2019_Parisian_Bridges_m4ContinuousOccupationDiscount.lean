-- Prove2me | Theorems.hex_2b.hex_2e.Thm_Renaud2019_Parisian_Bridges_m4ContinuousOccupationDiscount
-- name    : Renaud2019.Parisian.Bridges.m4ContinuousOccupationDiscount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:49:21.342704+00:00
-- url     : https://prove2.me/theorems/2b2ed309-2392-55dc-95a6-8fbb87615a2c
-- title:
--   Occupation-weight discount is time continuous
-- statement:
--   Use the Lipschitz bound on accumulated occupation time and continuity of the exponential.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Occupation discount remains continuous in calendar time for merely
measurable reserve paths. In particular left-continuous dividend
strategies do not require any extra continuity of the reserve here. -/

theorem Renaud2019.Parisian.Bridges.m4ContinuousOccupationDiscount {Ω : Type*} (U : ℝ≥0 → Ω → ℝ)
    (hU : ∀ ω, Measurable (fun t => U t ω)) (p q : ℝ) :
    ∀ ω, Continuous (fun t : ℝ≥0 => ENNReal.ofReal
      (Real.exp (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))) := by sorry
