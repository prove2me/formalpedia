-- Prove2me | solution 1 for Noba2021.Bridges.pathMeasureDominatedByCumulativeIncrements
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:53:31.552916+00:00
-- url     : https://prove2.me/submissions/dae14b34-dde8-44ad-86f8-d5076bda40aa

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_cb.hex_77.Thm_Noba2021_Bridges_pathMeasureAdd
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (A B : ℝ≥0 → ℝ)
    (hB : Monotone B) (hB0 : 0 ≤ B 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hBr : ∀ t, ContinuousWithinAt B (Ici t) t)
    (hm : Monotone (fun t => A t-B t))
    (h0 : 0 ≤ A 0-B 0) : pathMeasure B ≤ pathMeasure A := by
  let C (t : ℝ≥0) := A t-B t
  have hc : ∀ t, ContinuousWithinAt C (Ici t) t := fun t => (hAr t).sub (hBr t)
  have heq : A = fun t => B t+C t := funext fun _ => by dsimp [C]; ring
  have H := Noba2021.Bridges.pathMeasureAdd B C hB hB0 hBr hm h0 hc
  rw [← heq] at H
  rw [H]
  exact Measure.le_add_right le_rfl
