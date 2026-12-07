-- Prove2me | Theorems.hex_36.hex_96.Thm_GlobalTheory_SecForm_ChernTwo_four_sub
-- name    : GlobalTheory.SecForm.ChernTwo.four_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:21:13.979118+00:00
-- url     : https://prove2.me/theorems/3696cc80-a3c1-5d13-89cc-abc5b5f2ba00
-- title:
--   Chern Two: four sub
-- statement:
--   The Chern Two construction uses the four sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEq.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEq.lean#L55-L57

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

theorem GlobalTheory.SecForm.ChernTwo.four_sub (f g : Fin n → Fin n → Fin n → Fin n → ℂ) :
    four (fun a b c d => f a b c d - g a b c d) = four f - four g := by sorry
