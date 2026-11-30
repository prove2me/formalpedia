-- Prove2me | solution 1 for Kyprianou.Ch05.positiveDilationSetLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:14:09.474379+00:00
-- url     : https://prove2.me/submissions/6acfd431-2bbf-416b-95f5-2fdd59b01e28

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Positive dilation change of variables for nonnegative integrals. -/
theorem solution (x : Real) (hx : 0 < x) (f : Real → ENNReal) (hf : Measurable f)
    (A : Set Real) (hA : MeasurableSet A) :
    (∫⁻ u in (fun u : Real => u/x) ⁻¹' A, f u ∂volume) =
      ENNReal.ofReal x * ∫⁻ v in A, f (x*v) ∂volume := by
  let S := (fun u : Real => u/x) ⁻¹' A
  have hS : MeasurableSet S := hA.preimage (by fun_prop)
  have he : (fun v : Real => x*v) ⁻¹' S = A := by
    ext v
    change x*v/x ∈ A ↔ v ∈ A
    rw [show x*v/x = v by field_simp [hx.ne']]
  have hm : ENNReal.ofReal x • Measure.map (fun v : Real => x*v) volume = volume := by
    simpa only [abs_of_pos hx] using Real.smul_map_volume_mul_left hx.ne'
  change (∫⁻ u in S, f u ∂volume) = _
  conv_lhs => rw [← hm, setLIntegral_smul_measure, setLIntegral_map hS hf (by fun_prop), he]
  rfl
