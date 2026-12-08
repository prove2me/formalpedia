-- Prove2me | Theorems.hex_1b.hex_4a.Thm_Noba2018_Periodic_Bridges_actual_cash_expectation_recursion
-- name    : Noba2018.Periodic.Bridges.actual_cash_expectation_recursion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:22:32.214482+00:00
-- url     : https://prove2.me/theorems/1b4ad32a-a149-523d-9162-19ea4df5e6be
-- title:
--   Exact one-step recurrence of actual killed periodic cash
-- statement:
--   Exact one-step recurrence of actual killed periodic cash.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
import Theorems.hex_64.hex_f6.Thm_Noba2018_Periodic_Bridges_joint_restart_at_observation
import Theorems.hex_9e.hex_76.Thm_Noba2018_Periodic_Bridges_path_barrier_earned_measurable
import Theorems.hex_0a.hex_a4.Thm_Noba2018_Periodic_Bridges_cash_expectation_recursion
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
import Theorems.hex_6e.hex_e9.Thm_Noba2018_Periodic_observation_stopped_history
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal Topology _root_.Classical
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open scoped ENNReal _root_.Classical

theorem Noba2018.Periodic.Bridges.actual_cash_expectation_recursion {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q r x b : ℝ)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hStop : ∀ n t, MeasurableSet[𝓕 t] {w | T n w ≤ t})
    (hRuin : IsStoppingTime 𝓕 (ruinTime L x (fun _ _ => 0)))
    (K : Measure ℝ)
    (hK : ∀ A : Set ℝ, MeasurableSet A → K A =
      ∫⁻ w, if (T 0 w : ℝ≥0∞) ≤ ruinTime L x (fun _ _ => 0) w ∧
        x+L.X (T 0 w) w ∈ A then ENNReal.ofReal (Real.exp (-q*(T 0 w : ℝ))) else 0 ∂P) :
    let E := fun n z => ∫⁻ w, pathBarrierEarned (fun t => L.X t w) (fun j => T j w) q z b n ∂P
    (∀ n z, Measurable (fun w => pathBarrierEarned (fun t => L.X t w) (fun j => T j w) q z b n)) ∧
    (∀ n, Measurable (E n)) ∧
    E 0 x = ∫⁻ y, ENNReal.ofReal (max 0 (y-b)) ∂K ∧
    (∀ n, E (n+1) x = ∫⁻ y, E n (min b y) ∂K) := by sorry
