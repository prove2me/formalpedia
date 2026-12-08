-- Prove2me | solution 1 for Noba2018.Periodic.exponentialPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:24:00.054568+00:00
-- url     : https://prove2.me/submissions/9111fe1c-682b-447a-ac99-6538e90dd99f

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

theorem solution (c y : ℝ) (hc : c ≠ 0) :
    (∫ s in (0 : ℝ)..y, Real.exp (c*s)) = (Real.exp (c*y)-1)/c := by
  let F (s : ℝ) := Real.exp (c*s)/c
  have hh (s : ℝ) : HasDerivAt F (Real.exp (c*s)) s := by
    have H : HasDerivAt F (c*Real.exp (c*s)/c) s := by
      simpa only [F,id_eq,mul_one,mul_comm] using (((hasDerivAt_id s).const_mul c).exp).div_const c
    have hc' : c*Real.exp (c*s)/c = Real.exp (c*s) := by
      field_simp [hc]
    rw [hc'] at H
    exact H
  have hi : Continuous (fun s : ℝ => Real.exp (c*s)) := by fun_prop
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc (0 : ℝ) y) => hh s) (hi.intervalIntegrable 0 y)
  rw [H]
  simp [F,sub_div]

#print axioms solution
