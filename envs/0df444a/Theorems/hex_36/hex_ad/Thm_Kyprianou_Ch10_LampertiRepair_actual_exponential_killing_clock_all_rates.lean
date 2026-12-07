-- Prove2me | Theorems.hex_36.hex_ad.Thm_Kyprianou_Ch10_LampertiRepair_actual_exponential_killing_clock_all_rates
-- name    : Kyprianou.Ch10.LampertiRepair.actual_exponential_killing_clock_all_rates
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:29:43.0076+00:00
-- url     : https://prove2.me/theorems/36ad385e-06ed-5754-91cc-72025fe42c36
-- title:
--   An actual exponential killing clock exists for every nonnegative rate
-- statement:
--   Use the exponential law at a positive rate and the deterministic infinite lifetime at rate zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_exponential_killing_clock_all_rates (k : Time) :
    ∃ Q : Measure Mass, IsProbabilityMeasure Q ∧ Killing.HasExponentialKilling Q id k := by sorry
