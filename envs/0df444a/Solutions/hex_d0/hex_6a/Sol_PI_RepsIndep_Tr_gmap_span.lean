-- Prove2me | solution 1 for PI.RepsIndep.Tr.gmap_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:27:24.130127+00:00
-- url     : https://prove2.me/submissions/7978d193-e351-4ba2-967a-e4b50cae8f51

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective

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
theorem _root_.solution (γ : S.V ≃ₗ[E] S.V) (s : Set S.V) :
    Formalism.HermitianLatticesTheory.gmap γ (Submodule.span (𝓞 E) s) = Submodule.span (𝓞 E) (γ '' s) := by
  rw [Formalism.HermitianLatticesTheory.gmap, Submodule.map_span]
  rfl
end PI.RepsIndep.Tr
