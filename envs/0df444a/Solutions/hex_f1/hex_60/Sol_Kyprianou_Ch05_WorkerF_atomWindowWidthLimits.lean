-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.atomWindowWidthLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:39:10.771864+00:00
-- url     : https://prove2.me/submissions/dce1e19f-7afd-4c4f-9233-f573a3ef9848

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false


/-- Both window slopes converge to the correct limiting bounds as width decreases. -/
theorem solution
    (d a c : ℝ)
    (hp : Tendsto (fun h : ℝ => (Real.exp (a*h)-1)/h)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds a))
    (hn : Tendsto (fun h : ℝ => (Real.exp ((-a)*h)-1)/h)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (-a))) :
    Tendsto (fun h : ℝ => c*d*(Real.exp (a*h)-1)/h)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (c*d*a)) ∧
    Tendsto (fun h : ℝ => d*(1-Real.exp (-a*h))/(h*c))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (d*a/c)) := by
  constructor
  · convert hp.const_mul (c*d) using 1
    ext h
    ring
  · have ht := ((hn.neg).const_mul d).div_const c
    rw [neg_neg] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    ring
