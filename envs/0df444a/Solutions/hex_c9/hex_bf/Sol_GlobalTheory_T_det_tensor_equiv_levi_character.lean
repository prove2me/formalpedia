-- Prove2me | solution 1 for GlobalTheory.T.det_tensor_equiv_levi_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:20:38.079554+00:00
-- url     : https://prove2.me/submissions/0d138d81-63ce-4f71-9d09-6acbf79cfcac

import Mathlib
import Definitions.hex_48.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTensorEquivLeviCharacter
import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_64.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTensorEquivLeviCharacterStatement
import Theorems.hex_a6.hex_0d.Thm_GlobalTheory_SmGL_Exponents_nonempty_piTensor_detRep_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R β : Type) [CommRing R] [Fintype β] (c : β → Type) [∀ j, Fintype (c j)] [∀ j, DecidableEq (c j)] (χ : β → Rˣ →* ℂˣ), Nonempty ((piTensor fun j => detRep (c j) (χ j)).Equiv (ofChar (leviChar c χ))) := by
  first | exact @GlobalTheory.SmGL.Exponents.nonempty_piTensor_detRep_equiv | exact GlobalTheory.SmGL.Exponents.nonempty_piTensor_detRep_equiv | (intros; apply GlobalTheory.SmGL.Exponents.nonempty_piTensor_detRep_equiv <;> assumption)
end _root_.GlobalTheory.T
