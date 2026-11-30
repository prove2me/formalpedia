-- Prove2me | solution 1 for re_inner_projE0
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:26:20.093562+00:00
-- url     : https://prove2.me/submissions/d4709f4e-8ae6-4c8e-9490-7f86f546e109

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

theorem solution (x : L2N) : RCLike.re ⟪x, projE0 x⟫_ℂ = ‖x 0‖ ^ 2 := by
  simp [projE0, e0, lp.inner_single_left, lp.inner_single_right, inner_smul_right, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
