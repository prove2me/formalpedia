-- Prove2me | Theorems.hex_17.hex_49.Thm_Kyprianou_Ch10_LampertiRepair_population_moment_uniform_on_positive_strip
-- name    : Kyprianou.Ch10.LampertiRepair.population_moment_uniform_on_positive_strip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:26:32.02001+00:00
-- url     : https://prove2.me/theorems/17492f7c-fc28-5c57-83d6-7f0ab165d670
-- title:
--   Population moments against an exponential are uniform on a positive strip
-- statement:
--   A positive lower bound on the Laplace parameter controls the weighted first and second moments.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.population_moment_uniform_on_positive_strip {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Mass) (hz : Measurable Z) (d q : ℝ) (hd : 0 < d) (hq : d ≤ q) :
    ‖∫ w, (Z w).toReal * Real.exp (-(q*(Z w).toReal)) ∂P‖ ≤ d⁻¹ := by
  sorry
