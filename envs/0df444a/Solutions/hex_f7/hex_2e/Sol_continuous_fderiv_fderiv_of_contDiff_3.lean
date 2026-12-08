-- Prove2me | solution 3 for continuous_fderiv_fderiv_of_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:52:35.092781+00:00
-- url     : https://prove2.me/submissions/a3b961dd-e342-4317-8fee-aee69e650f46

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold fderiv; first | fun_prop | continuity | measurability | simp_all | aesop)
