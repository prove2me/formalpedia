-- Prove2me | solution 1 for GlobalTheory.SvNAnyChar.scaleSnd_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:39:03.061665+00:00
-- url     : https://prove2.me/submissions/90c10739-1a14-4a86-ac92-8c3b90b792a5

import Mathlib
import Definitions.hex_83.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatTransverseLagrangiaStatement
import Definitions.hex_1e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterConductorExists
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatAnyCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.SvNAnyChar
namespace GlobalTheory.SvNAnyChar
theorem _root_.solution {k : Type} [Field k] {κ : Type} (c : k) (w : (κ → k) × (κ → k)) :
    (scaleSnd c w).2 = c • w.2 := rfl
end GlobalTheory.SvNAnyChar
