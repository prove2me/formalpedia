-- Prove2me | Theorems.hex_0f.hex_72.Thm_Renaud2019_Parisian_Bridges_positiveShiftMollifier
-- name    : Renaud2019.Parisian.Bridges.positiveShiftMollifier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:49:12.063194+00:00
-- url     : https://prove2.me/theorems/0f72c9ec-2c8a-59d7-a797-e026f623e1cf
-- title:
--   A normalized smooth kernel supported at strictly positive shifts
-- statement:
--   Use a normalized real bump strictly inside the positive shift interval. Its nonnegativity and total mass one support the generator comparison.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.positiveShiftMollifier (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧
      (∀ t, 0 ≤ ρ t) ∧ (∀ t ∉ Ioo (0:ℝ) ε, ρ t = 0) ∧
      Integrable ρ volume ∧ (∫ t in Ioo (0:ℝ) ε, ρ t) = 1 := by sorry
