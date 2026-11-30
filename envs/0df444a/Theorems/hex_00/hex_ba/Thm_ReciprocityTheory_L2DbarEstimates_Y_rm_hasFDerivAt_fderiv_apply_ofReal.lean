-- Prove2me | Theorems.hex_00.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Y_rm_hasFDerivAt_fderiv_apply_ofReal
-- name    : ReciprocityTheory.L2DbarEstimates.Y.rm_hasFDerivAt_fderiv_apply_ofReal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T11:00:40.789918+00:00
-- url     : https://prove2.me/theorems/00bacd0c-f5eb-43c9-94d6-c486dc820cc1
-- title:
--   Y: rm has FDeriv At fderiv apply of Real
-- statement:
--   The Y construction uses the rm has FDeriv At fderiv apply of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/PlurisubharmonicCharts/RegMaxA.lean#L173-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/PlurisubharmonicCharts/RegMaxA.lean#L173-L184

import Definitions.hex_d5.hex_2f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_GROWCountStatement
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem ReciprocityTheory.L2DbarEstimates.Y.rm_hasFDerivAt_fderiv_apply_ofReal (F : V n → ℝ) (y : V n) (hF : ContDiffAt ℝ 2 F y)
    (w : V n) :
    HasFDerivAt (fun x => ((fderiv ℝ F x w : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ F) y).flip w)) y := by sorry
