-- Prove2me | solution 1 for P2M_GlobalTheory_PolyRealU_coord_star__3c45849f52ce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:59:59.003494+00:00
-- url     : https://prove2.me/submissions/f1ed032e-1654-4250-ae02-ad2fc0c86420

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_ec.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoproductAdjoin
import Definitions.hex_dc.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_ContinuousEntryPairings_UnitaryCoordinateAlgebraDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.PolyRealU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
omit [NumberField E] [IsCMField E]
namespace GlobalTheory.PolyRealU
theorem _root_.solution (τ : E →+* ℂ) (z : Cinf E) : coord τ (star z) = star (coord τ z) := by
  unfold coord
  split_ifs <;> rfl
end GlobalTheory.PolyRealU
