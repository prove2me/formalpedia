-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.tiltedScalePositiveDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:56:01.866911+00:00
-- url     : https://prove2.me/submissions/d66689db-dd25-4ad6-8222-0ce098617e4d

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open Set Filter
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (s x : ℝ) (hs : 0 < s) (hx : 0 < x)
    (hW : 0 < W x) (hD : DifferentiableAt ℝ W x)
    (hm : MonotoneOn (fun z => Real.exp (-s*z)*W z) (Ici 0)) :
    0 < deriv W x := by
  have H : HasDerivAt (fun z => Real.exp (-s*z)*W z)
      (Real.exp (-s*x)*(deriv W x-s*W x)) x := by
    have HD := (((hasDerivAt_id x).const_mul (-s)).exp).mul hD.hasDerivAt
    have H' : HasDerivAt (fun z : ℝ => Real.exp (-s*z)*W z)
        ((Real.exp (-s*x)*(-s))*W x+Real.exp (-s*x)*deriv W x) x := by
      simpa only [id,Function.comp_apply,one_mul,mul_one,Pi.mul_def] using HD
    rw [show Real.exp (-s*x)*(deriv W x-s*W x) =
        (Real.exp (-s*x)*(-s))*W x+Real.exp (-s*x)*deriv W x by ring]
    exact H' 
  have hN := hm.derivWithin_nonneg (x := x)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx), H.deriv] at hN
  have h : 0 ≤ deriv W x-s*W x := by
    by_contra! h
    exact (not_lt_of_ge hN) (mul_neg_of_pos_of_neg (Real.exp_pos _) h)
  linarith [mul_pos hs hW]
