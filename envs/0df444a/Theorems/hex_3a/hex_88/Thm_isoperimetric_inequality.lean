-- Prove2me | Theorems.hex_3a.hex_88.Thm_isoperimetric_inequality
-- name    : isoperimetric_inequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:16:55.747865+00:00
-- url     : https://prove2.me/theorems/3a88b681-2e1c-4892-9eae-2ec92dd5aa93
-- title:
--   isoperimetric inequality: isoperimetric inequality
-- statement:
--   The isoperimetric inequality construction uses the isoperimetric inequality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Isoperimetric.lean#L19-L76
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Isoperimetric.lean#L19-L76

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_24.hex_a2.Def_Isoperimetric_BrunnMinkowski
import Definitions.hex_f7.hex_7c.Def_Isoperimetric_Isoperimetric
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise

theorem isoperimetric_inequality
    {d : ℕ} {ε : ℝ} (hε : ε > 0) {A : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hA_nonempty : A.Nonempty) (hA_measurable : MeasurableSet A) (hA_finite : volume A ≠ ⊤)
    : (d + 1) * (volume A) ^ (1 - ((d:ℝ)+1)⁻¹)
      * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ^ ((d:ℝ)+1)⁻¹
      ≤ (volume (A + Metric.ball 0 ε) - volume A) / ENNReal.ofReal ε := by sorry
