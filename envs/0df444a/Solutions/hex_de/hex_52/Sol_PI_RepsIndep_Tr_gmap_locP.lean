-- Prove2me | solution 1 for PI.RepsIndep.Tr.gmap_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:55:13.650387+00:00
-- url     : https://prove2.me/submissions/fd083cff-f073-4537-a60d-7b0d244bce5e

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Theorems.hex_d2.hex_96.Thm_PI_RepsIndep_Tr_gmap_locS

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
theorem _root_.solution (γ : S.V ≃ₗ[E] S.V) (p : Ideal (𝓞 E)) [p.IsPrime] (L : Submodule (𝓞 E) S.V) :
    Formalism.HermitianLatticesTheory.gmap γ (Formalism.HermitianLatticesTheory.localization₂ p L) = Formalism.HermitianLatticesTheory.localization₂ p (Formalism.HermitianLatticesTheory.gmap γ L) :=
  gmap_locS γ p.primeCompl L
end PI.RepsIndep.Tr
