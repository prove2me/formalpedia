-- Prove2me | solution 1 for continuous_fderiv_fderiv_of_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:33:30.603582+00:00
-- url     : https://prove2.me/submissions/e5c644c7-b148-46e9-8e8b-e41d4ed0416e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) :=
  (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
