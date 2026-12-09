-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.dividendLossIsMeanGradient
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:58:00.581346+00:00
-- url     : https://prove2.me/submissions/5f5a9686-064c-4a47-9de7-a2bd5dd4b25f

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

open MeasureTheory Set intervalIntegral
open scoped Topology
set_option autoImplicit false
noncomputable section

theorem solution (f d : ℝ → ℝ) (hd : Continuous d)
    (hf : ∀ x, HasDerivAt f (d x) x)
    (z a b : ℝ) :
    f (z-a)-f (z-b) =
      (b-a)* (∫ u in Ioo (0:ℝ) 1, d (z-((1-u)*a+u*b))) := by
  let L (u : ℝ) := z-((1-u)*a+u*b)
  have hL (u : ℝ) : HasDerivAt L (-(b-a)) u := by
    have H := (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).mul_const a).add
      ((hasDerivAt_id' u).mul_const b)
    have H' := (hasDerivAt_const u z).sub H
    change HasDerivAt L (0-((0-1)*a+1*b)) u at H'
    convert H' using 1 <;> ring
  have hG (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun v => f (L v)) (-(b-a)*d (L u)) u := by
    simpa only [Function.comp_def, mul_comm] using ((hf _).comp u (hL u))
  have hcontL : Continuous L := continuous_iff_continuousAt.mpr fun y => (hL y).continuousAt
  have hi : IntervalIntegrable (fun u => -(b-a)*d (L u)) volume 0 1 :=
    (continuous_const.mul (hd.comp hcontL)).intervalIntegrable 0 1
  have H := integral_eq_sub_of_hasDerivAt hG hi
  rw [intervalIntegral.integral_const_mul, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at H
  have h0 : L 0 = z-a := by simp [L]
  have h1 : L 1 = z-b := by simp [L]
  rw [h0,h1] at H
  have he : f (z-a)-f (z-b) = - (f (z-b)-f (z-a)) := by ring
  rw [he, ← H]
  ring
