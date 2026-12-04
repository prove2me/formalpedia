-- Prove2me | Theorems.hex_3d.hex_0e.Thm_measurableRealPairStrictCrossingCertificateV1
-- name    : measurableRealPairStrictCrossingCertificateV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:34:37.543009+00:00
-- url     : https://prove2.me/theorems/3d0eda69-8d5c-5d78-aac9-2a18997df5d9
-- title:
--   A coordinate-measurable marked crossing test for a monotone real pair
-- statement:
--   For each positive level and four Borel mark sets, there is a measurable set of real bivariate paths whose membership, on monotone right-continuous pairs with zero initial height, is exactly the selected strict crossing certificate.
-- source:
--   Kyprianou (2006), Exercise 7.5, measurable selected crossing of bivariate ladder processes.

import Theorems.hex_09.hex_5a.Thm_Kyprianou_Ch05_monotonePassageClockBorelV1
import Theorems.hex_a9.hex_89.Thm_Kyprianou_Ch05_bivariateMarkedEventBorelV1
open Set Filter MeasureTheory Topology Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem measurableRealPairStrictCrossingCertificateV1
    (x : ℝ) (hx : 0 < x) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    ∃ C : Set (NNReal → ℝ × ℝ), MeasurableSet C ∧
      ∀ f g : NNReal → ℝ, Monotone f → Monotone g → g 0 = 0 →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, ContinuousWithinAt g (Ici t) t) →
        ((fun t => (f t,g t)) ∈ C ↔ ∃ s : NNReal, 0 < s ∧
          (∀ r < s, g r ≤ x) ∧ x < g s ∧
          Function.leftLim g s ∈ Icc (0:ℝ) x ∧ g s-x ∈ A ∧
          x-Function.leftLim g s ∈ B ∧ f s-Function.leftLim f s ∈ T ∧
          Function.leftLim f s ∈ S) := by
  sorry
