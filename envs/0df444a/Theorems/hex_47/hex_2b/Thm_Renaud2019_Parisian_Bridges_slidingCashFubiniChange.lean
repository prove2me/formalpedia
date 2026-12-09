-- Prove2me | Theorems.hex_47.hex_2b.Thm_Renaud2019_Parisian_Bridges_slidingCashFubiniChange
-- name    : Renaud2019.Parisian.Bridges.slidingCashFubiniChange
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:55:39.746105+00:00
-- url     : https://prove2.me/theorems/472b8c36-e0cd-5857-b580-99224d9fc6e2
-- title:
--   Change variables in frozen cash integration
-- statement:
--   Fubini changes the order of the sample time and dividend time, then an affine substitution sends the reversed interval to the unit interval. The half-open payment endpoints are kept exact.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal
set_option autoImplicit false
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.slidingCashFubiniChange (μ : Measure ℝ) [SFinite μ] (A : ℝ × ℝ → ℝ)
    (T h : ℝ) (hh : 0 < h)
    (hI : Integrable (fun z : ℝ × ℝ =>
      if z.1 ∈ Ioo (0:ℝ) T ∧ z.2 ∈ Ico z.1 (z.1+h) then A z else 0)
      ((volume : Measure ℝ).prod μ)) :
    (∫ s in Ioo (0:ℝ) T, ∫ t in Ico s (s+h), A (s,t) ∂μ) =
      h * (∫ t, (∫ v in Ioo (0:ℝ) 1,
        if t-v*h ∈ Ioo (0:ℝ) T then A (t-v*h,t) else 0) ∂μ) := by sorry
