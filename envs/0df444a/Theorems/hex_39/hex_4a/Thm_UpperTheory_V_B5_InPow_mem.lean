-- Prove2me | Theorems.hex_39.hex_4a.Thm_UpperTheory_V_B5_InPow_mem
-- name    : UpperTheory.V.B5.InPow.mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:51:41.392138+00:00
-- url     : https://prove2.me/theorems/394a5e2c-c4ef-46a1-9ed0-920de5aaa08c
-- title:
--   In Pow: mem
-- statement:
--   The In Pow construction uses the mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L158-L161

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4

theorem UpperTheory.V.B5.InPow.mem {l : ℕ} [Fact l.Prime] {t : ℕ} {x : ℚ} (hx : InPow l t x) : x ∈ Zl l := by sorry
