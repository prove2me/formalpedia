-- Prove2me | Theorems.hex_27.hex_29.Thm_GlobalTheory_ColumnForm_isAvg_bot
-- name    : GlobalTheory.ColumnForm.isAvg_bot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:57:09.313593+00:00
-- url     : https://prove2.me/theorems/2729b9ab-14cb-5204-a6ff-e599d40d6889
-- title:
--   Column Form: is Avg bot
-- statement:
--   The Column Form construction uses the is Avg bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsHermPairSelf.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsHermPairSelf.lean#L59-L63

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_22.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsHermPairSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.ColumnForm
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}

theorem GlobalTheory.ColumnForm.isAvg_bot {X : Type} [AddCommGroup X] (u : Representation ℂ (Multiplicative X) V) :
    IsAvg u ⊥ (fun _ => 1) 1 := by sorry
