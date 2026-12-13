-- Prove2me | Theorems.hex_37.hex_29.Thm_RefractedLevy2010_Bridges_weightedDerivativeTailPositive
-- name    : RefractedLevy2010.Bridges.weightedDerivativeTailPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:41:55.930633+00:00
-- url     : https://prove2.me/theorems/372997e3-a1ec-5d60-83b7-b33dc1ab275e
-- title:
--   Weighted derivative tail of an increasing scale function is strictly positive
-- statement:
--   A positive increase across an interval gives positive integral of the derivative. The positive exponential weight preserves this strict lower bound on the tail.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter

theorem RefractedLevy2010.Bridges.weightedDerivativeTailPositive (W : ℝ → ℝ) (r b : ℝ) (hb : 0 < b) (hr : 0 ≤ r)
    (hc : ContDiffOn ℝ 1 W (Ioi 0))
    (hm : MonotoneOn W (Ioi 0))
    (hinc : ∃ x > b, W b < W x)
    (hInt : IntegrableOn (fun y => Real.exp (-r*y)*deriv W y) (Ioi b)) :
    0 < ∫ y in Ioi b, Real.exp (-r*y)*deriv W y  := by sorry
