-- Prove2me | Theorems.hex_43.hex_31.Thm_Noba2018_Periodic_sum_observation_measure_eq_count_increment
-- name    : Noba2018.Periodic.sum_observation_measure_eq_count_increment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:25:21.665139+00:00
-- url     : https://prove2.me/theorems/43316fe8-0743-536a-95b4-4c56d6ba0d98
-- title:
--   Epoch rectangle counts equal the Poisson count increment
-- statement:
--   Epoch rectangle counts equal the Poisson count increment.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- An observation on (s,t] contributes once for each index between the counts
at s and t. Tonelli turns this pathwise index calculation into a measure
identity on predictable rectangles. -/

theorem Noba2018.Periodic.sum_observation_measure_eq_count_increment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet A) :
    (∑' n, P {ω | T n ω ∈ Ioc s t ∧ ω ∈ A}) =
      ∫⁻ ω, (↑(count T t ω-count T s ω) : ℝ≥0∞) *
        A.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by sorry
