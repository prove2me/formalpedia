-- Prove2me | solution 1 for integral_sq_eig_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:36.20479+00:00
-- url     : https://prove2.me/submissions/7f2ad15f-3493-4b34-901f-5e3f67c0ad31

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {e : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} (he : ⟪e, e⟫_ℝ = 1) :
    ∫ x in ball (0 : ℂ) 1, (a x * e x) ^ 2 ≤ A ^ 2 := by
  have h := integral_sq_mul_weight_le hw.bound (Lp.memLp e)
  rw [← norm_Lp_sq_eq, ← real_inner_self_eq_norm_sq, he, mul_one] at h
  exact h
