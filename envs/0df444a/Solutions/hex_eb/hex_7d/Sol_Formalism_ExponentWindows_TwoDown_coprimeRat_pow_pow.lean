-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.coprimeRat_pow_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:55:15.332938+00:00
-- url     : https://prove2.me/submissions/afa5b190-fc3e-4bf3-a59a-b7ce54122597

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
import Theorems.hex_a9.hex_df.Thm_Formalism_ExponentWindows_TwoDown_coprimeRat_symm
import Theorems.hex_d9.hex_bb.Thm_Formalism_ExponentWindows_TwoDown_coprimeRat_pow_right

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
theorem _root_.solution {f g : PowerSeries O} (h : CoprimeRat ϖ f g) (k m : ℕ) :
    CoprimeRat ϖ (f ^ k) (g ^ m) :=
  coprimeRat_symm ϖ (coprimeRat_pow_right ϖ (coprimeRat_symm ϖ (coprimeRat_pow_right ϖ h m)) k)
end Formalism.ExponentWindows.TwoDown
