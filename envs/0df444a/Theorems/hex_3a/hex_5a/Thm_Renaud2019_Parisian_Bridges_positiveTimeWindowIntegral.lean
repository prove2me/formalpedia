-- Prove2me | Theorems.hex_3a.hex_5a.Thm_Renaud2019_Parisian_Bridges_positiveTimeWindowIntegral
-- name    : Renaud2019.Parisian.Bridges.positiveTimeWindowIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:39.454759+00:00
-- url     : https://prove2.me/theorems/3a5acac5-ce74-5f63-9be5-983f796f284d
-- title:
--   Transfer finite-window integrals to nonnegative time
-- statement:
--   Change variables via the positive-time Lebesgue map, remove endpoints of zero measure, and convert the nonnegative real integral to an extended integral.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set Filter
open Kyprianou.Ch08
open scoped NNReal ENNReal
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.positiveTimeWindowIntegral (T : ℝ≥0) (f : ℝ≥0 → ℝ) (hf : Measurable f)
    (hfi : IntegrableOn (fun s : ℝ => f s.toNNReal) (Ioo (0:ℝ) (T:ℝ)))
    (hn : ∀ s, 0 ≤ f s) :
    (∫⁻ s : ℝ≥0, if s<T then ENNReal.ofReal (f s) else 0 ∂positiveTimeLebesgue) =
        ENNReal.ofReal (∫ s in (0:ℝ)..(T:ℝ), f s.toNNReal) := by sorry
