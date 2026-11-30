-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.rsm_pow_gauss_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:31:05.959588+00:00
-- url     : https://prove2.me/submissions/261a9817-e6cc-4908-8cb8-9bb16a930d41

import Mathlib
import Definitions.hex_05.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RSubMean

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Metric Set
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (k : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ k * Real.exp (-y ^ 2)) (Ioi 0) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by
    have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos hk
  simp only [Real.rpow_natCast, neg_mul, one_mul] at h
  exact h
end ReciprocityTheory.ChartRestriction.G.I2
