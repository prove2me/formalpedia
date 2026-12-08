-- Prove2me | Theorems.hex_1f.hex_b0.Thm_Noba2018_Periodic_finite_time_window_measure_facts
-- name    : Noba2018.Periodic.finite_time_window_measure_facts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:36:08.545698+00:00
-- url     : https://prove2.me/theorems/1fb0b826-8d58-5ff9-909d-2de9acdd3270
-- title:
--   Time intensity measure on a finite observation window
-- statement:
--   Time intensity measure on a finite observation window.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.NormNum

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false


/-- Lebesgue time restricted to a nonnegative horizon, viewed as a measure on
nonnegative reals. Its tail after s has length (H−s)⁺, and zero has no atom. -/

theorem Noba2018.Periodic.finite_time_window_measure_facts (H : ℝ≥0) :
    let M := ((volume : Measure ℝ).restrict (Icc 0 (H : ℝ))).map Real.toNNReal
    M {0} = 0 ∧ (∀ s : ℝ≥0, M (Ioi s) = (H-s : ℝ≥0)) ∧
    M univ = (H : ℝ≥0∞) := by sorry
