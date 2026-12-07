-- Prove2me | Theorems.hex_19.hex_b7.Thm_GlobalTheory_SecForm_DdcGerm_delAt_germ
-- name    : GlobalTheory.SecForm.DdcGerm.delAt_germ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:21:27.020056+00:00
-- url     : https://prove2.me/theorems/19b78ece-97a7-55eb-87e0-d1f17232f876
-- title:
--   Ddc Germ: del At germ
-- statement:
--   The Ddc Germ construction uses the del At germ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcEqOfLocalEq.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcEqOfLocalEq.lean#L18-L21

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm GlobalTheory.SecForm.DdcGerm

theorem GlobalTheory.SecForm.DdcGerm.delAt_germ {n : ℕ} {α β : V n → Alt n} {v : V n} (h : α =ᶠ[𝓝 v] β) : delAt α v = delAt β v := by sorry
