-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.coprimeRat_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:35:50.598224+00:00
-- url     : https://prove2.me/submissions/d7b1e708-4d95-4cde-9377-55bbb45b3397

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] (ϖ : O)
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution {f g h : PowerSeries O} (h1 : CoprimeRat ϖ f g)
    (h2 : CoprimeRat ϖ f h) : CoprimeRat ϖ f (g * h) := by
  obtain ⟨N, a, a', e1⟩ := h1
  obtain ⟨M, c, c', e2⟩ := h2
  exact ⟨N + M, a * (c * f + c' * h) + a' * g * c, a' * c', by
    rw [pow_add, map_mul, ← e1, ← e2]; ring⟩
end Formalism.ExponentWindows.TwoDown
