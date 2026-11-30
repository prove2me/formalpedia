-- Prove2me | Theorems.hex_10.hex_61.Thm_Kyprianou_Ch04_exercise45PRMUnitWindowV1
-- name    : Kyprianou.Ch04.exercise45PRMUnitWindowV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:35:52.402443+00:00
-- url     : https://prove2.me/theorems/1061c04e-ee8a-5cee-9722-e4496c8bcb45
-- title:
--   Finite Poisson windows consist of simple unit atoms
-- statement:
--   A finite Poisson time-mark window has unit atoms with distinct times and exactly the singleton-mass-one marks.
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- Finite Poisson windows consist of simple unit atoms. -/
theorem Kyprianou.Ch04.exercise45PRMUnitWindowV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B) (hfin : ν B < ⊤) (H : ℕ) :
    ∀ᵐ w ∂P, ∃ F : Finset (ℝ × ℝ),
      (N.N w).restrict (Ioc (0:ℝ) (H:ℝ) ×ˢ B) = ∑ p ∈ F, Measure.dirac p ∧
      (∀ p, p ∈ F ↔ p ∈ Ioc (0:ℝ) (H:ℝ) ×ˢ B ∧ N.N w {p} = 1) ∧
      (∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q) := by
  sorry
