-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.m_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:28:52.303207+00:00
-- url     : https://prove2.me/submissions/76a8c535-442f-45d6-ab02-257c1fcbda95

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Theorems.hex_e3.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_mna_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (G : GAtP p) (h2 : G.FinClasses) (hs2 : G.M ≤ G.Mna) : Module.Finite G.O G.M := by
  haveI := mna_finite G h2
  exact Module.Finite.of_injective (Submodule.inclusion hs2) (Submodule.inclusion_injective hs2)
end Formalism.MainNotions.FormalGroupSystem.Pf
