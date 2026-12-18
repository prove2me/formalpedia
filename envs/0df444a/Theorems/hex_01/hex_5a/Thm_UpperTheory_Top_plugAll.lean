-- Prove2me | Theorems.hex_01.hex_5a.Thm_UpperTheory_Top_plugAll
-- name    : UpperTheory.Top.plugAll
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:27:46.231481+00:00
-- url     : https://prove2.me/theorems/015a48d6-67dd-5166-b713-b4751278dd53
-- title:
--   Top: plug All
-- statement:
--   The Top construction uses the plug All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/EveryCharacter.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/EveryCharacter.lean#L16-L18

import Definitions.hex_14.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ShapeOf
import Definitions.hex_c5.hex_92.Def_Development_AutomorphicArithmetic_CharacterBoxes_ShapeWin
import Definitions.hex_1f.hex_c9.Def_Development_AutomorphicArithmetic_CharacterBoxes_SupplyChi
import Definitions.hex_eb.hex_bf.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imprimitive
import Definitions.hex_b7.hex_2e.Def_Development_AutomorphicArithmetic_CharacterBoxes_EveryCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc

theorem UpperTheory.Top.plugAll (hG : GlobalTheory.GLq.Green) (hV : UpperTheory.Top.VWin)
    (h : Nonempty (Hyps (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DRS)) : UpperTheory.EveryCharacter := by sorry
