-- Prove2me | Theorems.hex_3d.hex_5c.Thm_GlobalTheory_CxForm_ChernDel_delAt_sum_smul
-- name    : GlobalTheory.CxForm.ChernDel.delAt_sum_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:31:34.807964+00:00
-- url     : https://prove2.me/theorems/3d5c6271-8f16-5ff1-af08-78528c506b8d
-- title:
--   Chern Del: del At sum smul
-- statement:
--   The Chern Del construction uses the del At sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelChernFormOfGramMatrixEqZero.lean#L83-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelChernFormOfGramMatrixEqZero.lean#L83-L97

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

theorem GlobalTheory.CxForm.ChernDel.delAt_sum_smul {ι : Type} [Fintype ι] {v : V n} {u : ι → V n → ℂ} (hu : ∀ i, DifferentiableAt ℝ (u i) v)
    (α : ι → Alt n) :
    delAt (fun x => ∑ i, u i x • α i) v = ∑ c, ∑ i, del (u i) v (coordVec c) • (dz c * α i) := by sorry
