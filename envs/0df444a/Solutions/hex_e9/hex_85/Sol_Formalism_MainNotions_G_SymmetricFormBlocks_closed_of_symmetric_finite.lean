-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_symmetric_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:37:41.333969+00:00
-- url     : https://prove2.me/submissions/3faef4df-8d02-4595-b644-1d4a53cf0442

import Definitions.hex_95.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_IntegralityFromMetricOfOrthogonalityWindow
import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
import Definitions.hex_8b.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryFinitenessWindowLevelDimOnAdmissible
import Theorems.hex_a4.hex_33.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_orthogonal_of_symmetric_finite
import Theorems.hex_61.hex_4e.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_integrality_from_metric_of_orthogonality_window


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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hY : RestYbc) (hO : OrthLat) (h : SymmetryFinitenessWindowLevelDimOnAdmissible D) : IntegralityFromMetricForLargeConstants D :=
  integrality_from_metric_of_orthogonality_window D hY (orthogonal_of_symmetric_finite D hO h)
end Formalism.MainNotions.G.SymmetricFormBlocks
