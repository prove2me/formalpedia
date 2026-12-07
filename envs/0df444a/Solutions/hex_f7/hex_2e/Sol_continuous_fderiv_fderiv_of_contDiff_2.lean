-- Prove2me | solution 2 for continuous_fderiv_fderiv_of_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:51:02.742287+00:00
-- url     : https://prove2.me/submissions/61149d8a-eba4-4790-b276-1f55594e9f29

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem solution {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
