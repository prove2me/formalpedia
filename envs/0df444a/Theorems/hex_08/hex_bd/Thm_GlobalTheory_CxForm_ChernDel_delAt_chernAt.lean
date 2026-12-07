-- Prove2me | Theorems.hex_08.hex_bd.Thm_GlobalTheory_CxForm_ChernDel_delAt_chernAt
-- name    : GlobalTheory.CxForm.ChernDel.delAt_chernAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:31:59.983588+00:00
-- url     : https://prove2.me/theorems/08bd480a-42a1-5c0e-8eb7-ab1730036faa
-- title:
--   Chern Del: del At chern At
-- statement:
--   The Chern Del construction uses the del At chern At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelChernFormOfGramMatrixEqZero.lean#L200-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelChernFormOfGramMatrixEqZero.lean#L200-L231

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

theorem GlobalTheory.CxForm.ChernDel.delAt_chernAt : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (H : V n → Matrix r r ℂ) (s : Set (V n)), IsOpen s → (∀ a b, ContDiffOn ℝ ∞ (fun v => H v a b) s) → (∀ v ∈ s, IsUnit (H v).det) → ∀ (j : ℕ), ∀ v ∈ s, delAt (fun w => (chernAt H w j : Alt n)) v = 0 := by sorry
