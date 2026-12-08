-- Prove2me | solution 3 for BookProof.RadialMollifier.continuous_polarSymm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:20:07.696757+00:00
-- url     : https://prove2.me/submissions/3fbc5bad-949a-43d3-b972-e0bd5e6d2192

-- Generated from ChapterRadialMollifier.lean — theorem BookProof.RadialMollifier.continuous_polarSymm
import Mathlib
import Definitions.hex_fc.hex_a4.Def_ChapterRadialMollifier
open BookProof.RadialMollifier



open MeasureTheory Metric Set Complex intervalIntegral Real
open scoped Convolution Topology ContDiff Real

noncomputable section
theorem solution : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Complex.polarCoord.symm; first | fun_prop | continuity | measurability | simp_all | aesop)
