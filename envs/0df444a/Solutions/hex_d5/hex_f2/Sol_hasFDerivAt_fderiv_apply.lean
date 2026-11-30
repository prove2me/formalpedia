-- Prove2me | solution 1 for hasFDerivAt_fderiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:55.662037+00:00
-- url     : https://prove2.me/submissions/b851677b-c029-4bad-9dd6-d4e9b7f528c5

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) z).flip v) z := by
  have h := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have := h.clm_apply (hasFDerivAt_const v z)
  simpa using this
