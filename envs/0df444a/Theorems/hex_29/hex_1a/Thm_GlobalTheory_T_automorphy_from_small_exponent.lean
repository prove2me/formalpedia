-- Prove2me | Theorems.hex_29.hex_1a.Thm_GlobalTheory_T_automorphy_from_small_exponent
-- name    : GlobalTheory.T.automorphy_from_small_exponent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:28:35.270127+00:00
-- url     : https://prove2.me/theorems/291a7d03-5548-57fd-9c19-0ea744a36987
-- title:
--   T: automorphy from small exponent
-- statement:
--   The T construction uses the automorphy from small exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphyFromSmallExponentStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphyFromSmallExponentStatement.lean#L5-L6

import Mathlib
import Definitions.hex_19.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphyFromSmallExponent
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_28.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphyFromSmallExponentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.automorphy_from_small_exponent : GlobalTheory.ExpTie.SmallSt → GlobalTheory.FrameAut.AutSt := by sorry
