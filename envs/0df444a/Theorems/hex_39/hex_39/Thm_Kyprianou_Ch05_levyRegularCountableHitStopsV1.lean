-- Prove2me | Theorems.hex_39.hex_39.Thm_Kyprianou_Ch05_levyRegularCountableHitStopsV1
-- name    : Kyprianou.Ch05.levyRegularCountableHitStopsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:11:17.766049+00:00
-- url     : https://prove2.me/theorems/3939ceda-6fbe-5970-be6d-ddbe87489293
-- title:
--   Regular countable level sets admit shrinking finite hitting stops
-- statement:
--   The singleton clocks are strictly positive almost surely by right continuity, so all countable tails remain regular. Apply the finite clock approximation and singleton hitting attainment.
-- source:
--   Bretagnolle (1971), Lemma 1; Kyprianou (2006), Exercise 5.9

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyRegularCountableHitStopsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ) (hy : ∀ n, y n ≠ 0)
    (hreg : P {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {y n} w) = 0} = 1) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      (∀ n, IsStoppingTime F (τ n)) ∧
      (∀ n w, τ n w ≤ ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0)) ∧
      (∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
        ∃ j : ℕ, n ≤ j ∧ X ((τ n w).untopD 0) w = y j) := by sorry
