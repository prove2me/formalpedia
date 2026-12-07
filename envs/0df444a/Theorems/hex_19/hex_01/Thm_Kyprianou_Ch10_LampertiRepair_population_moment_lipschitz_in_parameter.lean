-- Prove2me | Theorems.hex_19.hex_01.Thm_Kyprianou_Ch10_LampertiRepair_population_moment_lipschitz_in_parameter
-- name    : Kyprianou.Ch10.LampertiRepair.population_moment_lipschitz_in_parameter
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:26:49.149528+00:00
-- url     : https://prove2.me/theorems/190195ae-4416-580c-9901-40536213956a
-- title:
--   An exponentially damped population moment is locally Lipschitz in the parameter
-- statement:
--   Apply the scalar mean-value bound uniformly over the positive strip and integrate.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.population_moment_lipschitz_in_parameter {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Mass) (hz : Measurable Z) (d a b : ℝ) (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b) :
    let M (q : ℝ) := ∫ w, (Z w).toReal * Real.exp (-(q*(Z w).toReal)) ∂P
    ‖M b-M a‖ ≤ ((d/2)⁻¹)^2 * ‖b-a‖ := by
  sorry
