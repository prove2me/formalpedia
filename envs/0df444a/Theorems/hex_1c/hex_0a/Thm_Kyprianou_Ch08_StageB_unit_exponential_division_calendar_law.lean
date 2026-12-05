-- Prove2me | Theorems.hex_1c.hex_0a.Thm_Kyprianou_Ch08_StageB_unit_exponential_division_calendar_law
-- name    : Kyprianou.Ch08.StageB.unit_exponential_division_calendar_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:58:01.096351+00:00
-- url     : https://prove2.me/theorems/1c0ad63f-6445-5c14-9a3f-5d080684759c
-- title:
--   Unit exponential division represents every positive calendar rate
-- statement:
--   If E has the unit-rate exponential distribution on the real line and p>0, the random variable E/p has the rate-p exponential distribution. Thus all positive-rate observation clocks can be realized on one product space.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Probability.Distributions.Exponential

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- A single unit-rate real exponential observation gives every
positive calendar rate by deterministic division. -/

theorem Kyprianou.Ch08.StageB.unit_exponential_division_calendar_law (p : ℝ) (hp : 0 < p) :
    (expMeasure 1).map (fun x : ℝ => x / p) = expMeasure p := by sorry
