-- Prove2me | solution 1 for coefAng_apply_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:49:59.851732+00:00
-- url     : https://prove2.me/submissions/61739e9d-c48b-4dac-8f4e-860289f63f4b

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (F : ℂ → ℂ) (r θ : ℝ) (x : L2N) (n : ℕ) :
    coefAng F k r θ x (n + 1) =
      -(I * k / 2) * (dAng F r θ * x (n + 2) + (starRingEnd ℂ) (dAng F r θ) * x n) := by
  simp only [coefAng, opX, opY, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, 
    show ∀ (y : L2N) (n : ℕ), shift y (n + 1) = y n from fun _ _ => rfl, shiftAdj_apply]
  generalize dAng F r θ = d
  rw [← Complex.re_add_im d]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring_nf; rw [I_sq]; ring
