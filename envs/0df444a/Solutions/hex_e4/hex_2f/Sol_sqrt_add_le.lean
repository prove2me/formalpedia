-- Prove2me | solution 1 for sqrt_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:59:49.165763+00:00
-- url     : https://prove2.me/submissions/9bead617-787c-466d-b811-0d0969f5c2b1

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsum_nonneg : 0 ≤ Real.sqrt a + Real.sqrt b := by
    apply add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  rw [← Real.sqrt_sq hsum_nonneg]
  apply Real.sqrt_le_sqrt
  ring_nf
  have h1 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
  have h2 : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
  have h3 : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by
    apply mul_nonneg
    apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg a)
    exact Real.sqrt_nonneg b
  linarith
