-- Prove2me | Theorems.hex_1f.hex_91.Thm_GlobalTheory_TorsionForm_FlatAcyc_contr_contr
-- name    : GlobalTheory.TorsionForm.FlatAcyc.contr_contr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:33:41.490813+00:00
-- url     : https://prove2.me/theorems/1f913b3b-0c6f-4d67-8069-01062e1a47db
-- title:
--   Flat Acyc: contr contr
-- statement:
--   The Flat Acyc construction uses the contr contr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L60-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L60-L75

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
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
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc

theorem GlobalTheory.TorsionForm.FlatAcyc.contr_contr {m : ℕ} (i j : Fin m) (w : Ext m) :
    contr i (contr j w) = -contr j (contr i w) := by sorry
