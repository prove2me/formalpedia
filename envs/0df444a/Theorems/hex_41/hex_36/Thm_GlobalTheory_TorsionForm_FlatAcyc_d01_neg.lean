-- Prove2me | Theorems.hex_41.hex_36.Thm_GlobalTheory_TorsionForm_FlatAcyc_d01_neg
-- name    : GlobalTheory.TorsionForm.FlatAcyc.d01_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:53:04.956875+00:00
-- url     : https://prove2.me/theorems/4136fbfe-1009-41cd-ab1a-85c5ed7b84b8
-- title:
--   Flat Acyc: d01 neg
-- statement:
--   The Flat Acyc construction uses the d01 neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L79-L81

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

theorem GlobalTheory.TorsionForm.FlatAcyc.d01_neg {g m : ℕ} (F : (Fin g → ℂ) → Ext m) (z v : Fin g → ℂ) :
    d01 (fun z' => -F z') z v = -d01 F z v := by sorry
