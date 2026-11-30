-- Prove2me | Theorems.hex_1a.hex_24.Thm_P2M_GlobalTheory_T_extMap_one__ebe829cfde28
-- name    : P2M_GlobalTheory_T_extMap_one__ebe829cfde28
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:51:42.92735+00:00
-- url     : https://prove2.me/theorems/1a249880-cfc7-454e-bd85-227501f7b13a
-- title:
--   P2 M Global Theory T ext Map one  ebe829cfde28: P2 M Global Theory T ext Map one  ebe829cfde28
-- statement:
--   The P2 M Global Theory T ext Map one  ebe829cfde28 construction uses the P2 M Global Theory T ext Map one  ebe829cfde28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOne
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_extMap_one__ebe829cfde28 : ∀ {m : ℕ}, extMap (1 : Matrix (Fin m) (Fin m) ℂ) = ContinuousLinearMap.id ℂ (Ext m) := by sorry

alias «GlobalTheory».«T».«extMap_one'» := P2M_GlobalTheory_T_extMap_one__ebe829cfde28
