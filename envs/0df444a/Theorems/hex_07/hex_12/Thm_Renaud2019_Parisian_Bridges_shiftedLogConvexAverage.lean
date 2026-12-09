-- Prove2me | Theorems.hex_07.hex_12.Thm_Renaud2019_Parisian_Bridges_shiftedLogConvexAverage
-- name    : Renaud2019.Parisian.Bridges.shiftedLogConvexAverage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:47:29.373089+00:00
-- url     : https://prove2.me/theorems/0712b109-cb2d-5cee-8c1f-81bd3d49f9ed
-- title:
--   Positive translated averages preserve log-convexity
-- statement:
--   The positive translated average of a positive log-convex function is log-convex, by the normalized weighted geometric–arithmetic mean inequality.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.shiftedLogConvexAverage (f : ℝ → ℝ) (ν : Measure ℝ)
    (hν : ∀ᵐ y ∂ν, 0 < y)
    (hf : ∀ x > 0, 0 < f x)
    (hlog : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hI : ∀ x ≥ 0, Integrable (fun y => f (x+y)) ν)
    (hpos : ∀ x ≥ 0, 0 < ∫ y, f (x+y) ∂ν) :
    ConvexOn ℝ (Ici 0) (fun x => Real.log (∫ y, f (x+y) ∂ν)) := by sorry
