-- Prove2me | Theorems.hex_3b.hex_0f.Thm_Noba2021_Bridges_weightedKilledOccupationTest
-- name    : Noba2021.Bridges.weightedKilledOccupationTest
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:32:54.741155+00:00
-- url     : https://prove2.me/theorems/3b0fddef-5595-5bfa-b22c-a7b4ab071c94
-- title:
--   Discounted killed occupation measure integrates any nonnegative measurable test
-- statement:
--   Identify the resolvent with the pushforward of a weighted product measure and apply Tonelli.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.weightedKilledOccupationTest {Ω T V : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace V]
    (P : Measure Ω) [SFinite P] (m : Measure T) [SFinite m]
    (U : Measure V) (X : T × Ω → V) (hX : Measurable X)
    (S : Set (T × Ω)) (hS : MeasurableSet S) (d : T → ℝ≥0∞) (hd : Measurable d)
    (hU : ∀ A : Set V, MeasurableSet A →
      U A = ∫⁻ t, d t * P {ω | (t,ω)∈S ∧ X (t,ω)∈A} ∂m)
    (f : V → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y,f y ∂U) =
      ∫⁻ t, ∫⁻ ω, S.indicator (fun p => d p.1*f (X p)) (t,ω) ∂P ∂m := by sorry
