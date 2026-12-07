-- Prove2me | solution 1 for GlobalTheory.T.holomorphicDel_chernFormOfGramMatrix_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:43:31.023576+00:00
-- url     : https://prove2.me/submissions/17ddddea-882a-418f-a56e-0edd529e6cc0

import Mathlib
import Definitions.hex_30.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelChernFormOfGramMatrixEqZero
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_79.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelChernFormOfGramMatrixEqZeroStatement
import Theorems.hex_08.hex_bd.Thm_GlobalTheory_CxForm_ChernDel_delAt_chernAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open GlobalTheory.HermFrame GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ContDiff ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (H : V n → Matrix r r ℂ) (s : Set (V n)), IsOpen s → (∀ a b, ContDiffOn ℝ ∞ (fun v => H v a b) s) → (∀ v ∈ s, IsUnit (H v).det) → ∀ (j : ℕ), ∀ v ∈ s, delAt (fun w => (chernAt H w j : Alt n)) v = 0 := by
  first | exact @GlobalTheory.CxForm.ChernDel.delAt_chernAt | exact GlobalTheory.CxForm.ChernDel.delAt_chernAt | (intros; apply GlobalTheory.CxForm.ChernDel.delAt_chernAt <;> assumption)
end _root_.GlobalTheory.T
