-- Prove2me | Theorems.hex_0d.hex_9e.Thm_GlobalTheory_TorsionForm_FlatAcyc_sum_wedge_contr_apply
-- name    : GlobalTheory.TorsionForm.FlatAcyc.sum_wedge_contr_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:34:16.825504+00:00
-- url     : https://prove2.me/theorems/0d9e7dc6-b097-492a-9ddc-8b587b48ea26
-- title:
--   Flat Acyc: sum wedge contr apply
-- statement:
--   The Flat Acyc construction uses the sum wedge contr apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L115-L119

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc

theorem GlobalTheory.TorsionForm.FlatAcyc.sum_wedge_contr_apply {g : ℕ} (w : Ext (0 + 0 + g)) (S : Finset (Fin (0 + 0 + g))) :
    ∑ c : Fin g, wedge (dzb 0 c) (contr (dzb 0 c) w) S = S.card * w S := by sorry
