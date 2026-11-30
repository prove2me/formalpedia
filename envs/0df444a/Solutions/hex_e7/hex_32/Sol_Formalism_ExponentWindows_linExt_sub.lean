-- Prove2me | solution 1 for Formalism.ExponentWindows.linExt_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:56:37.047863+00:00
-- url     : https://prove2.me/submissions/5b7bf27e-5337-40f4-a01e-1c7cc48db039

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_a0.hex_5c.Thm_Formalism_ExponentWindows_linExt_apply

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
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (g₁ g₂ : (Fin r → O) →ₗ[O] O) (u : Fin r → PowerSeries O) :
    linExt (g₁ - g₂) u = linExt g₁ u - linExt g₂ u := by
  simp only [linExt_apply, LinearMap.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
end Formalism.ExponentWindows
