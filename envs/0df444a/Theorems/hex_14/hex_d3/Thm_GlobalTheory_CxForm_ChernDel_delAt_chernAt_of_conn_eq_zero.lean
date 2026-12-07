-- Prove2me | Theorems.hex_14.hex_d3.Thm_GlobalTheory_CxForm_ChernDel_delAt_chernAt_of_conn_eq_zero
-- name    : GlobalTheory.CxForm.ChernDel.delAt_chernAt_of_conn_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:31:34.810727+00:00
-- url     : https://prove2.me/theorems/14d37003-06f7-5c22-9091-2487569e7d85
-- title:
--   Chern Del: del At chern At of conn eq zero
-- statement:
--   The Chern Del construction uses the del At chern At of conn eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelChernFormOfGramMatrixEqZero.lean#L174-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelChernFormOfGramMatrixEqZero.lean#L174-L198

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_2f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormOfGramMatrixAtHolomorphicFrameChange
import Definitions.hex_30.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelChernFormOfGramMatrixEqZero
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.ChernDel
variable {n : ℕ}
variable {r : Type} [Fintype r] [DecidableEq r]

theorem GlobalTheory.CxForm.ChernDel.delAt_chernAt_of_conn_eq_zero {H : V n → Matrix r r ℂ} {v : V n} (h : MContDiffAt 3 H v)
    (hu : IsUnit (H v).det) (h0 : ∀ a, conn H v (coordVec a) = 0) (j : ℕ) :
    delAt (fun w => (chernAt H w j : Alt n)) v = 0 := by sorry
