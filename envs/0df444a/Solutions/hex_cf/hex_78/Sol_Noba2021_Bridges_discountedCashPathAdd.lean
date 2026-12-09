-- Prove2me | solution 1 for Noba2021.Bridges.discountedCashPathAdd
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:51:54.245225+00:00
-- url     : https://prove2.me/submissions/667ca413-429c-4ad8-b833-3e66c51ed9d9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_cb.hex_77.Thm_Noba2021_Bridges_pathMeasureAdd
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (A C : ℝ≥0 → ℝ)
    (hA : Monotone A) (hA0 : 0 ≤ A 0) (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hC : Monotone C) (hC0 : 0 ≤ C 0) (hCr : ∀ t, ContinuousWithinAt C (Ici t) t)
    (q : ℝ) :
    discountedIntegral q (fun t => A t+C t) =
      discountedIntegral q A + discountedIntegral q C := by
  unfold discountedIntegral AvramDividend.BailOut.discountedIntegral
  have hh : AvramDividend.BailOut.pathMeasure (fun t => A t+C t) =
      AvramDividend.BailOut.pathMeasure A + AvramDividend.BailOut.pathMeasure C :=
    Noba2021.Bridges.pathMeasureAdd A C hA hA0 hAr hC hC0 hCr
  rw [hh,lintegral_add_measure]
