-- Prove2me | solution 1 for fourierCoeffOn_eq_cf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:36:40.611196+00:00
-- url     : https://prove2.me/submissions/87e2e46b-6788-4da1-ba01-d632186e5adc

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (f : ℝ → ℂ) (m : ℤ) :
    fourierCoeffOn Real.two_pi_pos f m = cf f m := by
  rw [fourierCoeffOn_eq_integral, cf, sub_zero, real_smul]
  congr 1
  · push_cast; ring
  · refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [smul_eq_mul]
    congr 1
    rw [fourier_coe_apply]
    congr 1
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
