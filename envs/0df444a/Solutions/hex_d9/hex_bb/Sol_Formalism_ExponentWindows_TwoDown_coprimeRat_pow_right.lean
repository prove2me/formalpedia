-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.coprimeRat_pow_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:11:53.152624+00:00
-- url     : https://prove2.me/submissions/8364d00b-2950-449e-9f0f-165dcc5cc932

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
import Theorems.hex_42.hex_c2.Thm_Formalism_ExponentWindows_TwoDown_coprimeRat_one_right
import Theorems.hex_ef.hex_23.Thm_Formalism_ExponentWindows_TwoDown_coprimeRat_mul_right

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
theorem _root_.solution {f g : PowerSeries O} (h : CoprimeRat ϖ f g) (k : ℕ) :
    CoprimeRat ϖ f (g ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact coprimeRat_one_right ϖ f
  | succ k ih => rw [pow_succ]; exact coprimeRat_mul_right ϖ ih h
end Formalism.ExponentWindows.TwoDown
