-- Prove2me | solution 1 for norm_exp_mul_I_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:22:14.745134+00:00
-- url     : https://prove2.me/submissions/7ed13ce3-9f98-486c-b9ae-67bea62ed012

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_44.hex_fb.Thm_norm_exp_mul_I_sub_sq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
theorem _root_.solution {a b δ : ℝ} (h : |a - b| ≤ δ) (hδ : δ ≤ Real.pi) :
    ‖exp (a * I) - exp (b * I)‖ ≤ ‖exp (δ * I) - 1‖ := by
  have hab := norm_exp_mul_I_sub_sq a b
  have hd := norm_exp_mul_I_sub_sq δ 0
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at hd
  have hcos : Real.cos δ ≤ Real.cos (a - b) := by
    rw [← Real.cos_abs (a - b)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hδ h
  by_contra hcon
  push_neg at hcon
  nlinarith [norm_nonneg (exp (δ * I) - 1), norm_nonneg (exp (a * I) - exp (b * I))]
