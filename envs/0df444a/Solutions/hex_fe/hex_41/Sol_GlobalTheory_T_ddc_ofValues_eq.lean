-- Prove2me | solution 1 for GlobalTheory.T.ddc_ofValues_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:30:33.917252+00:00
-- url     : https://prove2.me/submissions/3295b5d5-fc50-4a2d-a3d2-0c8649c99801

import Mathlib
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEq
import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_76.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEqStatement
import Theorems.hex_93.hex_9a.Thm_GlobalTheory_SecForm_ddc_ofValues


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (α : V n → V n → V n → ℂ) (v : V n), (∀ a b, ContDiffAt ℝ 2 (fun x => α x (coordVec a) (coordVec b)) v) → kappa • delAt (dbarAt fun x => (ofValues (α x) : Alt n)) v = (ofValuesTwo (ddcForm α v) : Alt n) := by
  first | exact @GlobalTheory.SecForm.ddc_ofValues | exact GlobalTheory.SecForm.ddc_ofValues | (intros; apply GlobalTheory.SecForm.ddc_ofValues <;> assumption)
end _root_.GlobalTheory.T
