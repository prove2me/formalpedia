-- Prove2me | solution 1 for PI.RepsIndep.Tr.gmap_symm_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:30:43.445084+00:00
-- url     : https://prove2.me/submissions/922afad1-1af7-4480-b6c9-31c93c6a461e

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Theorems.hex_e8.hex_bb.Thm_PI_RepsIndep_Tr_mem_gmap
import Theorems.hex_3a.hex_da.Thm_PI_RepsIndep_Tr_ap_mem_gmap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.RepsIndep.Tr
theorem _root_.solution (γ : S.V ≃ₗ[E] S.V) (L : Submodule (𝓞 E) S.V) :
    Formalism.HermitianLatticesTheory.gmap γ.symm (Formalism.HermitianLatticesTheory.gmap γ L) = L := by
  ext x
  rw [mem_gmap, LinearEquiv.symm_symm, ap_mem_gmap]
end PI.RepsIndep.Tr
