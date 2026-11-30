-- Prove2me | solution 1 for Kyprianou.Ch05.positiveBarrierExponentialDilationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:53:41.378924+00:00
-- url     : https://prove2.me/submissions/bea5a244-2d00-4040-b8bf-58dd55e9e81b

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Positive spatial dilation of an exponentially weighted barrier integral. -/
theorem solution (m : Real → Real) (q t : Real) (ht : 0 < t) :
    (∫ x in Ioi (0 : Real), Real.exp (-q*x)*m (t*x)) =
      t⁻¹ * ∫ x in Ioi (0 : Real), Real.exp (-(q/t)*x)*m x := by
  let f : Real → Real := fun x => Real.exp (-(q/t)*x)*m x
  have he (x : Real) : Real.exp (-q*x)*m (t*x) = f (t*x) := by
    dsimp [f]
    congr 2
    field_simp [ht.ne'] <;> ring
  simp_rw [he]
  simpa only [mul_zero,smul_eq_mul,f] using integral_comp_mul_left_Ioi f 0 ht
