-- Prove2me | Theorems.hex_0d.hex_18.Thm_Kyprianou_Ch08_StageB_monotoneClippedScaleCDFHasNonnegativeRealExpressionV1
-- name    : Kyprianou.Ch08.StageB.monotoneClippedScaleCDFHasNonnegativeRealExpressionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:04:38.244786+00:00
-- url     : https://prove2.me/theorems/0d187e33-b3d4-5be6-84cc-b7ba62042712
-- title:
--   A monotone clipped scale CDF has a nonnegative real expression
-- statement:
--   For positive scale coefficient the actual monotone clipped scale CDF implies that its untruncated real formula is nonnegative throughout the interval.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.monotoneClippedScaleCDFHasNonnegativeRealExpressionV1 (W : ℝ → ℝ) (hWc : ContinuousOn W (Ici (0 : ℝ)))
    (hWm : MonotoneOn W (Ici (0 : ℝ))) (h0 : 0 ≤ W 0)
    (hWp : ∀ t > 0, 0 < W t) (a x C : ℝ) (hx : 0 ≤ x) (hC : 0 < C) :
    let F := fun y : ℝ => C*W y - (∫ t in (0 : ℝ)..(max (y-x) 0), W t)
    MonotoneOn (fun y => ENNReal.ofReal (F y)) (Icc (0 : ℝ) a) →
    ∀ y ∈ Icc (0 : ℝ) a, 0 ≤ F y := by sorry
