-- Prove2me | Theorems.hex_30.hex_b3.Thm_GlobalTheory_FlagFrame_form_expand
-- name    : GlobalTheory.FlagFrame.form_expand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:00:16.488515+00:00
-- url     : https://prove2.me/theorems/30b3666d-31e2-42bb-9444-4bf75c9242b6
-- title:
--   Flag Frame: form expand
-- statement:
--   The Flag Frame construction uses the form expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L74-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L74-L81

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

theorem GlobalTheory.FlagFrame.form_expand (K : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    form K v w = ∑ b, form K v (Pi.single b 1) * conj (w b) := by sorry
