-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.InvCutPfL.invCutPf_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:28:51.007347+00:00
-- url     : https://prove2.me/submissions/6ee76a86-54ab-4776-9c48-4b1b8434d874

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvLevCoreOfParts
import Definitions.hex_c8.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsUnitOfMk
import Definitions.hex_4c.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevBasicsD
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_4c.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_ReductionZeroOfPrincipalUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.InvCutPfL
open Formalism.MainNotions.N.Ln03 Formalism.MainNotions.UnusedSlot80.InvCut
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.UnusedSlot80.InvCutPfL
theorem _root_.solution {k n : ℕ} (h : k ≤ n) {z w : ℤ_[l]}
    (e : PadicInt.toZModPow n z = PadicInt.toZModPow n w) :
    PadicInt.toZModPow k z = PadicInt.toZModPow k w := by
  rw [← PadicInt.zmod_cast_comp_toZModPow k n h, RingHom.comp_apply, RingHom.comp_apply, e]
end Formalism.MainNotions.UnusedSlot80.InvCutPfL
