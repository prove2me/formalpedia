-- Prove2me | solution 1 for P2M_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_LeafWCov_of__4018c367e714
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:11:38.064979+00:00
-- url     : https://prove2.me/submissions/7c70906e-5bd1-4682-a096-854a09839139

import Definitions.hex_f4.hex_97.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPf
import Definitions.hex_72.hex_3e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPfB
import Theorems.hex_be.hex_ce.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_LeafCovLoc_of
import Theorems.hex_95.hex_83.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_LeafWCov_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
theorem _root_.solution (hG : LeafGeo) (hP : LeafPLoc) (hW : LeafWLoc) : LeafWCov :=
  LeafWCov_of hG (LeafCovLoc_of hP) hW
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
