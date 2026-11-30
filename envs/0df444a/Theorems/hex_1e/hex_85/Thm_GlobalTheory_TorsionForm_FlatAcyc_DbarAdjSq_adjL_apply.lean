-- Prove2me | Theorems.hex_1e.hex_85.Thm_GlobalTheory_TorsionForm_FlatAcyc_DbarAdjSq_adjL_apply
-- name    : GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.adjL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:51.80688+00:00
-- url     : https://prove2.me/theorems/1e85072d-0831-4729-aaae-c3cf68811129
-- title:
--   Dbar Adj Sq: adj L apply
-- statement:
--   The Dbar Adj Sq construction uses the adj L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10ProductRuleSymmetric.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10ProductRuleSymmetric.lean#L22-L24

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_2d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10ProductRuleSymmetric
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
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq

theorem GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.adjL_apply {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (a : Fin g) (w : Ext (0 + 0 + g)) :
    adjL G a w = -∑ c, G a c • contr (dzb 0 c) w := by sorry
