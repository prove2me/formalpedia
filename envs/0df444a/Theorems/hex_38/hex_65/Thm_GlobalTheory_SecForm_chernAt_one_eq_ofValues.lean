-- Prove2me | Theorems.hex_38.hex_65.Thm_GlobalTheory_SecForm_chernAt_one_eq_ofValues
-- name    : GlobalTheory.SecForm.chernAt_one_eq_ofValues
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:21:09.814698+00:00
-- url     : https://prove2.me/theorems/3865d031-25cb-57c1-9cd7-361960ec3ff5
-- title:
--   Sec Form: chern At one eq of Values
-- statement:
--   The Sec Form construction uses the chern At one eq of Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtOneEq.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtOneEq.lean#L13-L22

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_39.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtOneEq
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.SecForm

theorem GlobalTheory.SecForm.chernAt_one_eq_ofValues {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (G : V n → Matrix r r ℂ) (v : V n) :
    chernAt G v 1 = ofValues (chernOne G v) := by sorry
