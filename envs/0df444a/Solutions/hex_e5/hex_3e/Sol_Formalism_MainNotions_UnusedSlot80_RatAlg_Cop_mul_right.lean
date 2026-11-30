-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.RatAlg.Cop.mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:07:20.496243+00:00
-- url     : https://prove2.me/submissions/687a9ef3-debf-49b5-8e6e-2cc48045b458

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_b4.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalInputsFromLiterature

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.RatAlg
variable {R : Type*} [CommRing R]
namespace Formalism.MainNotions.UnusedSlot80.RatAlg
namespace Cop
theorem _root_.solution {t a b c : R} (hb : Cop t a b) (hc : Cop t a c) : Cop t a (b * c) := by
  obtain ⟨κ₁, x₁, y₁, h₁⟩ := hb
  obtain ⟨κ₂, x₂, y₂, h₂⟩ := hc
  refine ⟨κ₁ + κ₂, x₁ * x₂ * a + x₁ * y₂ * c + y₁ * b * x₂, y₁ * y₂, ?_⟩
  rw [pow_add, h₁, h₂]
  ring
end Cop
end Formalism.MainNotions.UnusedSlot80.RatAlg
