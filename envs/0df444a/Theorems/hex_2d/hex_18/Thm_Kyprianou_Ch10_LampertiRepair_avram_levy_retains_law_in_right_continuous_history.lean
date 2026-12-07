-- Prove2me | Theorems.hex_2d.hex_18.Thm_Kyprianou_Ch10_LampertiRepair_avram_levy_retains_law_in_right_continuous_history
-- name    : Kyprianou.Ch10.LampertiRepair.avram_levy_retains_law_in_right_continuous_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:10:45.595579+00:00
-- url     : https://prove2.me/theorems/2d181b5f-f9a3-50b4-bd31-cef30e754495
-- title:
--   The same reflected Lévy driver remains Lévy in its right-continuous history
-- statement:
--   Test the true observed event and an increment at times decreasing to the requested instant. Continuity and bounded convergence retain the same product law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open AvramDividend.Classical

theorem Kyprianou.Ch10.LampertiRepair.avram_levy_retains_law_in_right_continuous_history {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (L : SpectrallyNegativeLevy P F)
    : ∃ L' : SpectrallyNegativeLevy P F.rightCont,
      L'.X = L.X ∧ L'.c = L.c ∧ L'.σ = L.σ ∧ L'.ν = L.ν := by sorry
