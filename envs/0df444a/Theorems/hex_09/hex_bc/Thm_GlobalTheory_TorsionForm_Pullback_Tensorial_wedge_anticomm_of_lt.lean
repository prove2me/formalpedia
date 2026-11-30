-- Prove2me | Theorems.hex_09.hex_bc.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_wedge_anticomm_of_lt
-- name    : GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_anticomm_of_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:30.982274+00:00
-- url     : https://prove2.me/theorems/09bcb345-f33c-4573-97b9-9feeb43d5ae9
-- title:
--   Tensorial: wedge anticomm of lt
-- statement:
--   The Tensorial construction uses the wedge anticomm of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L31-L41

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.Tensorial

theorem GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_anticomm_of_lt {m : ℕ} {i j : Fin m} (h : i < j) (w : Ext m) :
    wedge i (wedge j w) = -wedge j (wedge i w) := by sorry
