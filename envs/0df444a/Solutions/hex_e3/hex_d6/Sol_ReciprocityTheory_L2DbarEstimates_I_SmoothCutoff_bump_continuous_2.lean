-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.I.SmoothCutoff.bump_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:06:05.332706+00:00
-- url     : https://prove2.me/submissions/e42ab0e0-ca33-41d3-bc75-bfd554045f52

import Definitions.hex_e4.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_BergmanExistsStatement
import Definitions.hex_2d.hex_29.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_Cutoff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology
open scoped ENNReal ContDiff
open ReciprocityTheory.L2DbarEstimates.I.SmoothCutoff
theorem solution : Continuous bump := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold bump; first | fun_prop | continuity | measurability | simp_all | aesop)
