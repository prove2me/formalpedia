-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafHsSum_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:50:51.727159+00:00
-- url     : https://prove2.me/submissions/c54c75fd-d570-4f13-b039-30b19b42df48

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_46.hex_fc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsSumPfR
import Theorems.hex_c1.hex_b0.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafDiscSumH
import Theorems.hex_b5.hex_21.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafDblSum_of
import Theorems.hex_40.hex_a9.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafHsSum_of_dbl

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hS : LeafSum) (hP : LeafPbSum) : LeafHsSum := LeafHsSum_of_dbl hS (leafDblSum_of hP) leafDiscSumH
end LateralTheory.CohomologicalPurity.TubeCut
