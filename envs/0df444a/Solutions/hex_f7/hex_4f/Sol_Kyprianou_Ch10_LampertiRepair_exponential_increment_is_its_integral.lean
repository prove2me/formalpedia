-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.exponential_increment_is_its_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:48:43.798568+00:00
-- url     : https://prove2.me/submissions/820f9a68-69c2-4bc6-92ec-0261fcc43c39

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory Set
set_option autoImplicit false

theorem solution (ψ a b : ℝ) (hab : a ≤ b) :
    ψ * (∫ r in Ioc a b, Real.exp ((r-a)*ψ) ∂volume) =
      Real.exp ((b-a)*ψ) - 1 := by
  let f (r : ℝ) := Real.exp ((r-a)*ψ)
  have hD (r : ℝ) : HasDerivAt f (ψ * f r) r := by
    have H := (((hasDerivAt_id r).sub_const a).mul_const ψ).exp
    convert H using 1
    · simp [f]
    · simp [f,mul_comm]
  have hF : Continuous f := by unfold f; fun_prop
  have hJ : IntervalIntegrable (fun r => ψ * f r) volume a b :=
    ((continuous_const.mul hF).intervalIntegrable _ _)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hD r) hJ
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hab] at H
  simpa [f] using H
