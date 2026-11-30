-- Prove2me | solution 1 for norm_psi_deriv_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:04.513291+00:00
-- url     : https://prove2.me/submissions/b5de9ea6-7242-4e6a-aa39-ad9a6b76dab2

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution {c : ℂ} (hc : ‖c‖ < 1) :
    ‖2 * c / (1 + (starRingEnd ℂ) c * c)‖ < 1 := by
  rw [conj_mul']
  have h1 : (1 + (‖c‖ : ℂ) ^ 2) = ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_lt_one (by positivity)]
  simp only [norm_ofNat]
  nlinarith [sq_nonneg (1 - ‖c‖), norm_nonneg c]
