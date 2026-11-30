-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.twb_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:29:14.821054+00:00
-- url     : https://prove2.me/submissions/6fe78bd9-fa4b-4b00-a618-133a0a94542f

import Definitions.hex_e4.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_BergmanExistsStatement
import Definitions.hex_d2.hex_fd.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_TsupportDbSubset
import Definitions.hex_be.hex_6e.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_TwBound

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
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution (p a b T : ℝ) (D0 DP u : ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T)
    (h0 : ‖D0‖ ^ 2 ≤ a * T) (h1 : ‖DP‖ ^ 2 ≤ b * T) :
    ‖Complex.exp p * (D0 + u * DP)‖ ^ 2 ≤
      Real.exp (2 * p) * (Real.sqrt a + ‖u‖ * Real.sqrt b) ^ 2 * T := by
  have hD0 : ‖D0‖ ≤ Real.sqrt a * Real.sqrt T := by
    rw [← Real.sqrt_mul ha]
    have h2 := Real.abs_le_sqrt h0
    rwa [abs_of_nonneg (norm_nonneg _)] at h2
  have hDP : ‖DP‖ ≤ Real.sqrt b * Real.sqrt T := by
    rw [← Real.sqrt_mul hb]
    have h2 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (norm_nonneg _)] at h2
  have hsum : ‖D0 + u * DP‖ ≤ (Real.sqrt a + ‖u‖ * Real.sqrt b) * Real.sqrt T := by
    calc ‖D0 + u * DP‖ ≤ ‖D0‖ + ‖u‖ * ‖DP‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ Real.sqrt a * Real.sqrt T + ‖u‖ * (Real.sqrt b * Real.sqrt T) := by gcongr
      _ = (Real.sqrt a + ‖u‖ * Real.sqrt b) * Real.sqrt T := by ring
  have hT' : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
  have he : Real.exp p ^ 2 = Real.exp (2 * p) := by rw [sq, ← Real.exp_add, two_mul]
  rw [norm_mul, Complex.norm_exp_ofReal, mul_pow]
  calc Real.exp p ^ 2 * ‖D0 + u * DP‖ ^ 2
      ≤ Real.exp p ^ 2 * ((Real.sqrt a + ‖u‖ * Real.sqrt b) * Real.sqrt T) ^ 2 := by gcongr
    _ = Real.exp (2 * p) * (Real.sqrt a + ‖u‖ * Real.sqrt b) ^ 2 * T := by
        rw [mul_pow, hT', he]; ring
end ReciprocityTheory.L2DbarEstimates.I
