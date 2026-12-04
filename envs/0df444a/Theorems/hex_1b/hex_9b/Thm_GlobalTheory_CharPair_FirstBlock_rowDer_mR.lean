-- Prove2me | Theorems.hex_1b.hex_9b.Thm_GlobalTheory_CharPair_FirstBlock_rowDer_mR
-- name    : GlobalTheory.CharPair.FirstBlock.rowDer_mR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:57.193676+00:00
-- url     : https://prove2.me/theorems/1b9b2b68-80e4-5efe-b584-5841c7e0c527
-- title:
--   First Block: row Der m R
-- statement:
--   The First Block construction uses the row Der m R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionUpperLeftCommutesEmbedding.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionUpperLeftCommutesEmbedding.lean#L80-L83

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_78.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionUpperLeftCommutesEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.FirstBlock
variable {P Q R : ℕ}

theorem GlobalTheory.CharPair.FirstBlock.rowDer_mR (a a' i : Fin P) (b : Fin Q) :
    rowDer Q R a a' (mR P Q R i b) = if i = a' then mR P Q R a b else 0 := by sorry
