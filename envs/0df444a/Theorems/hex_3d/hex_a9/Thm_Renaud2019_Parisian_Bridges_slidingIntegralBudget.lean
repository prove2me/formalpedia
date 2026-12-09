-- Prove2me | Theorems.hex_3d.hex_a9.Thm_Renaud2019_Parisian_Bridges_slidingIntegralBudget
-- name    : Renaud2019.Parisian.Bridges.slidingIntegralBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:02.206759+00:00
-- url     : https://prove2.me/theorems/3da99853-17d7-5d77-83ae-e1593a46f66a
-- title:
--   Continuous sliding-window budget for bounded functions
-- statement:
--   Integrating the difference F(s+h)−F(s) over [0,T] cancels the middle and leaves the terminal h-window less the first one; for 0≤F≤M this is at most hM.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set intervalIntegral
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.slidingIntegralBudget (T h M : ℝ) (hT : 0 ≤ T) (hh : 0 ≤ h)
    (F : ℝ → ℝ) (hI : ∀ a b, IntervalIntegrable F volume a b)
    (hF : ∀ s ∈ Icc 0 (T+h), 0 ≤ F s ∧ F s ≤ M) :
    (∫ s in (0:ℝ)..T, (F (s+h)-F s)) ≤ h*M := by sorry
