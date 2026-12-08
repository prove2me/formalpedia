-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_tilt_of_exit_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:56:14.413483+00:00
-- url     : https://prove2.me/submissions/0e145061-5aa7-45b7-a9ba-4108e57b4cc7

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (φ : ℝ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < W x)
    (hbound : ∀ x t : ℝ, 0 < x → 0 < t →
      W x / W (x+t) ≤ Real.exp (-(φ*t))) :
    MonotoneOn (fun x : ℝ => Real.exp (-φ*x) * W x) (Ioi 0) := by
  intro x hx y hy hxy
  change Real.exp (-φ*x) * W x ≤ Real.exp (-φ*y) * W y
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have H := hbound x (y-x) hx (sub_pos.mpr hxy)
  rw [show x + (y-x) = y by ring, div_le_iff₀ (hpos y hy)] at H
  have M := mul_le_mul_of_nonneg_left H (Real.exp_nonneg (-φ*x))
  rw [← mul_assoc, ← Real.exp_add, show -φ*x + -(φ*(y-x)) = -φ*y by ring] at M
  exact M
