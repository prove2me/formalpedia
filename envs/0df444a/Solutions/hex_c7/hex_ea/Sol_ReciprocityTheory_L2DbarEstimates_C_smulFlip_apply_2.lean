-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.C.smulFlip_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:36:32.817484+00:00
-- url     : https://prove2.me/submissions/d918acf5-527f-4899-bf30-5cffaa417a57

import Definitions.hex_fd.hex_62.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_IntegralBumpProfOnePos
import Definitions.hex_80.hex_cc.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_RegConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal
theorem solution (a : ℂ) (r : ℝ) : smulFlip a r = (r : ℂ) * a := by 
  rfl
