-- Prove2me | Theorems.hex_21.hex_fb.Thm_GlobalTheory_CharBlock_mvExp_zero
-- name    : GlobalTheory.CharBlock.mvExp_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:19:40.743384+00:00
-- url     : https://prove2.me/theorems/21fbfc50-7633-5b81-ad7b-948bebc8fa8c
-- title:
--   Char Block: mv Exp zero
-- statement:
--   The Char Block construction uses the mv Exp zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/CharacterBlocksAttainBound.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/CharacterBlocksAttainBound.lean#L101-L104

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open GlobalTheory GlobalTheory.CharBlock
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries
variable {C : Type} [Field C]

theorem GlobalTheory.CharBlock.mvExp_zero {σ : Type} : mvExp (0 : MvPowerSeries σ C) = 1 := by sorry
