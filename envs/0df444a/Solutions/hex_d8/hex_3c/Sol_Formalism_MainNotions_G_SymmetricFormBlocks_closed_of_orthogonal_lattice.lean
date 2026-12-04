-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_orthogonal_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:53:39.312647+00:00
-- url     : https://prove2.me/submissions/51065e0d-3281-4d5c-b0b7-9bfdf10aec51

import Definitions.hex_4c.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryWindowOnAdmissible
import Definitions.hex_85.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CmapMemRestrictSupport
import Definitions.hex_7f.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOrthogonalLattice
import Theorems.hex_0d.hex_9c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_symmetric_dims
import Theorems.hex_a5.hex_8f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restFunY_proved


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hO : OrthLat) (h : SymmetryWindowOnAdmissible D) : Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D :=
  closed_of_symmetric_dims D restFunY_proved hO h
end Formalism.MainNotions.G.SymmetricFormBlocks
