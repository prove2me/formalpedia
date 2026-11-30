-- Prove2me | solution 1 for Annulus.Plank.ang_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:09.642066+00:00
-- url     : https://prove2.me/submissions/2c357627-3537-4961-b78a-4701851d11b7

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_d1.hex_0b.Thm_Annulus_Plank_inner_sq_add
public import Theorems.hex_49.hex_bd.Thm_Annulus_Plank_abs_inner_n_le


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution (P Q : Plank) : P.ang Q ≠ 0 ↔ inner ℝ (J P.n) Q.n ≠ 0 := by
  have h1 := P.abs_inner_n_le Q
  have h2 := P.inner_sq_add Q
  rw [ang, Ne, Real.arccos_eq_zero]
  constructor
  · intro h h'
    apply h
    rw [h'] at h2
    have : |inner ℝ P.n Q.n| ^ 2 = 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (inner ℝ P.n Q.n)]
  · intro h h'
    apply h
    have : |inner ℝ P.n Q.n| = 1 := le_antisymm h1 h'
    have h3 : inner ℝ P.n Q.n ^ 2 = 1 := by rw [← sq_abs, this, one_pow]
    have : inner ℝ (J P.n) Q.n ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
end Annulus.Plank
