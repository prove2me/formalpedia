-- Prove2me | solution 2 for P2M_Formalism_ExponentWindows_coprimeRat__pow_right_d453135298b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:51.392952+00:00
-- url     : https://prove2.me/submissions/8ac3034f-8448-45ff-9b53-4271369b3c70

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_77.hex_28.Thm_P2M_Formalism_ExponentWindows_coprimeRat__one_right_70ffcdb367df
import Theorems.hex_53.hex_71.Thm_P2M_Formalism_ExponentWindows_coprimeRat__mul_right_96476ee376b5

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
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (P Q : PowerSeries O) (h : CoprimeRat ϖ P Q) (n : ℕ) :
    CoprimeRat ϖ P (Q ^ n) := by
  induction n with
  | zero => simpa using coprimeRat₂_one_right ϖ P
  | succ n ih =>
    rw [pow_succ]
    exact coprimeRat₂_mul_right ϖ P _ _ ih h
end Formalism.ExponentWindows
