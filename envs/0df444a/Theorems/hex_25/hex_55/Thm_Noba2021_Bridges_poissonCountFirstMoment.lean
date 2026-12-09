-- Prove2me | Theorems.hex_25.hex_55.Thm_Noba2021_Bridges_poissonCountFirstMoment
-- name    : Noba2021.Bridges.poissonCountFirstMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:57:57.162297+00:00
-- url     : https://prove2.me/theorems/2555b855-b210-5372-9dec-1493790af85c
-- title:
--   Finite Poisson count has mean equal to its parameter
-- statement:
--   Shift the exponential series after canceling the count with its factorial to obtain integrability and the exact first moment.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.poissonCountFirstMoment (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) ∧
      (∫ n : ℕ, (n:ℝ) ∂poissonMeasure r)=(r:ℝ) := by sorry
