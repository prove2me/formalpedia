-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_exp_neg_wgt_le_shell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:15.823698+00:00
-- url     : https://prove2.me/submissions/bc225200-e3fd-451e-8e57-920c367bd0da

import Definitions.hex_8d.hex_00.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedB
import Definitions.hex_fa.hex_0c.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedC
import Definitions.hex_0d.hex_30.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FxExpNegWgtLeShell
import Theorems.hex_66.hex_77.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_exp_neg_wgt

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
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {M : Type*} (n : ℕ) (g : Fin n → M → ℂ) (ph ph2 : M → ℝ) (r : ℝ)
    (j : ℕ) (ε δ : ℝ) (hε : 0 < ε) (x : M) (hx : ε ^ 2 / 2 ≤ ev n g ph r x) :
    Real.exp (-wgt n g ph ph2 r j δ x) ≤
      Real.exp (-ph2 x - ((n : ℝ) + j) * ph x) * ev n g ph r x ^ (-(n : ℝ)) := by
  have ht : 0 < ev n g ph r x := lt_of_lt_of_le (by positivity) hx
  rw [fx_exp_neg_wgt n g ph ph2 r j δ x (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact Real.rpow_le_rpow_of_nonpos ht (by nlinarith [sq_nonneg δ])
    (neg_nonpos.mpr (Nat.cast_nonneg n))
end ReciprocityTheory.L2DbarEstimates.I
