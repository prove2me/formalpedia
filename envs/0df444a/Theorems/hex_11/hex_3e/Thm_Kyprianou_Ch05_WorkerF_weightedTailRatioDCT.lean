-- Prove2me | Theorems.hex_11.hex_3e.Thm_Kyprianou_Ch05_WorkerF_weightedTailRatioDCT
-- name    : Kyprianou.Ch05.WorkerF.weightedTailRatioDCT
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:01:43.519178+00:00
-- url     : https://prove2.me/theorems/113e91d2-18f5-54d7-bec2-68b39252d242
-- title:
--   weightedTailRatioDCT
-- statement:
--   Apply dominated convergence with nonnegative integrable weight, monotonicity of the tail and pointwise ratio convergence.
-- source:
--   Kyprianou (2006), Exercise 5.8, analytic helper

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.weightedTailRatioDCT
    (H w : ℝ → ℝ) (alpha : ℝ)
    (hH : Measurable H) (hAnti : Antitone H)
    (hNonneg : ∀ x, 0 ≤ H x)
    (hPos : ∀ x, 0 ≤ x → 0 < H x)
    (hw : Measurable w) (hwPos : ∀ y, 0 < y → 0 ≤ w y)
    (hwInt : IntegrableOn w (Ioi (0 : ℝ)))
    (hRatio : ∀ y, 0 < y →
      Tendsto (fun x => H (x + y) / H x) atTop
        (nhds (Real.exp (-alpha * y)))) :
    Tendsto (fun x => ∫ y in Ioi (0 : ℝ), w y * (H (x+y) / H x))
      atTop (nhds (∫ y in Ioi (0 : ℝ), w y * Real.exp (-alpha*y))) := by
  sorry
