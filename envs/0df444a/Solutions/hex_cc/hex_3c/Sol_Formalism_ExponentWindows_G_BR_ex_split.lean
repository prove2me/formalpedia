-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.ex_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:37:23.0372+00:00
-- url     : https://prove2.me/submissions/7fd176f4-c901-407b-81ea-2fbb336701f9

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_85.hex_0e.Thm_Formalism_ExponentWindows_G_BR_ex_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] {r : ℕ}
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (π : (Fin r → O) →ₗ[O] (Fin r → O)) (z : Fin r → PowerSeries O) :
    z = ex π z + ex (LinearMap.id - π) z := by
  funext l
  rw [Pi.add_apply, ex_apply, ex_apply, ← Finset.sum_add_distrib]
  have : ∀ k, z k * PowerSeries.C (π (sv O k) l) +
      z k * PowerSeries.C (((LinearMap.id : (Fin r → O) →ₗ[O] (Fin r → O)) - π) (sv O k) l) =
        z k * PowerSeries.C (sv O k l) := by
    intro k
    rw [← mul_add, ← map_add, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply,
      add_sub_cancel]
  simp only [this, sv]
  simp
end Formalism.ExponentWindows.G.BR
