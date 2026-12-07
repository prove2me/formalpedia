-- Prove2me | Theorems.hex_38.hex_6c.Thm_GlobalTheory_SecForm_ChernTwo_four_swap
-- name    : GlobalTheory.SecForm.ChernTwo.four_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:21:20.965406+00:00
-- url     : https://prove2.me/theorems/386c942b-b981-5c4c-8403-84f7a6d3c13f
-- title:
--   Chern Two: four swap
-- statement:
--   The Chern Two construction uses the four swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEq.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEq.lean#L38-L41

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_b1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm GlobalTheory.SecForm.ChernTwo
variable {n : ℕ}

theorem GlobalTheory.SecForm.ChernTwo.four_swap (f : Fin n → Fin n → Fin n → Fin n → ℂ) : four (fun a b c d => f c d a b) = four f := by sorry
