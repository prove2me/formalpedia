-- Prove2me | solution 2 for BookProof.RadialMollifier.continuous_polarSymm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:48:21.241482+00:00
-- url     : https://prove2.me/submissions/e0265ad4-5e65-4389-a9e1-67d117207bfa

-- Generated from ChapterRadialMollifier.lean — theorem BookProof.RadialMollifier.continuous_polarSymm
import Mathlib
import Definitions.hex_fc.hex_a4.Def_ChapterRadialMollifier
open BookProof.RadialMollifier



open MeasureTheory Metric Set Complex intervalIntegral Real
open scoped Convolution Topology ContDiff Real

noncomputable section
theorem solution : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
