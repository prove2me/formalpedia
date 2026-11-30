-- Prove2me | solution 1 for integral_sq_toLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:54.132889+00:00
-- url     : https://prove2.me/submissions/68ba84dd-6afe-4075-a21d-f96744eb2099

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) :
    ∫ x, (hf.toLp f) x ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1)) = ∫ x, f x ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1)) :=
  integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with x hx; rw [hx])
