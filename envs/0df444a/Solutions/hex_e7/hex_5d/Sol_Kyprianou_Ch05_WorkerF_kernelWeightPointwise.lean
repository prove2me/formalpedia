-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.kernelWeightPointwise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:26:11.704546+00:00
-- url     : https://prove2.me/submissions/21933f15-6052-467b-bdd3-781f4cefecb3

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- Rewrite a weighted exponential kernel as a constant times a single exponential weight. -/
theorem solution
    (a b v : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ENNReal.ofReal (a * Real.exp (-a*v)) *
      ENNReal.ofReal (Real.exp (-b*v)) =
      ENNReal.ofReal (a/(a+b)) *
        ENNReal.ofReal ((a+b)*Real.exp (-(a+b)*v)) := by
  have hab : 0 < a+b := by linarith
  rw [← ENNReal.ofReal_mul (mul_nonneg ha.le (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (div_nonneg ha.le hab.le)]
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  have he : -a*v + -b*v = -(a+b)*v := by ring
  rw [he]
  field_simp [ne_of_gt hab]
