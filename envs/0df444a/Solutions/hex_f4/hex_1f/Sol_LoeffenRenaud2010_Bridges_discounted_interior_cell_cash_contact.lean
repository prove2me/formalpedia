-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.discounted_interior_cell_cash_contact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:24:44.45322+00:00
-- url     : https://prove2.me/submissions/7962f26f-5474-4ce2-a144-c62f004be3a4

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped Interval
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (α B q t r p d : ℝ)
    (hα : 0 ≤ α) (hD : 0 ≤ d) (hP : 0 ≤ p-d) (hB : p ≤ B)
    (hwC : Continuous w)
    (hwD : ∀ z ∈ Icc 0 B, DifferentiableAt ℝ w z)
    (hG : ∀ z ∈ Icc 0 B, α ≤ deriv w z)
    (hI : ContinuousOn (deriv w) (Icc 0 B))
    (hQ : 0 ≤ q) (hTR : r ≤ t) :
    Real.exp (-q*t) * α * d ≤
      Real.exp (-q*t) * (w p - w (p-d)) ∧
    Real.exp (-q*t) * α * d ≤ Real.exp (-q*r) * α * d := by
  have ha : p-d ≤ p := sub_le_self _ hD
  have hin : Icc (p-d) p ⊆ Icc (0:ℝ) B := Icc_subset_Icc hP hB
  have hDer : (∫ z in (p-d)..p, deriv w z)=w p-w (p-d) := by
    refine intervalIntegral.integral_deriv_eq_sub ?_ ((hI.mono hin).intervalIntegrable_of_Icc ha)
    intro z hz
    rw [uIcc_of_le ha] at hz
    exact hwD z (hin hz)
  have hc : α*d ≤ w p-w (p-d) := by
    rw [← hDer]
    have H := intervalIntegral.integral_mono_on (μ := volume) ha intervalIntegrable_const
      ((hI.mono hin).intervalIntegrable_of_Icc ha)
      (fun z hz => hG z (hin hz))
    rw [intervalIntegral.integral_const,smul_eq_mul,show p-(p-d)=d by ring] at H
    simpa [mul_comm d] using H
  constructor
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_nonneg _)
  · have H : Real.exp (-q*t) ≤ Real.exp (-q*r) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hTR (neg_nonpos.mpr hQ))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H hα) hD
