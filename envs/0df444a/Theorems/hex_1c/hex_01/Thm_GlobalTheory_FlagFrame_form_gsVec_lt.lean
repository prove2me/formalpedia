-- Prove2me | Theorems.hex_1c.hex_01.Thm_GlobalTheory_FlagFrame_form_gsVec_lt
-- name    : GlobalTheory.FlagFrame.form_gsVec_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:00:36.61213+00:00
-- url     : https://prove2.me/theorems/1c015f82-fe33-4434-b9c9-53d5cf1056b5
-- title:
--   Flag Frame: form gs Vec lt
-- statement:
--   The Flag Frame construction uses the form gs Vec lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L83-L89

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {n : ℕ}

theorem GlobalTheory.FlagFrame.form_gsVec_lt {K : Matrix (Fin n) (Fin n) ℂ} (h : K.PosDef) {k l : Fin n} (hlk : l < k) :
    form K (gsVec K k) (gsVec K l) = 0 := by sorry
