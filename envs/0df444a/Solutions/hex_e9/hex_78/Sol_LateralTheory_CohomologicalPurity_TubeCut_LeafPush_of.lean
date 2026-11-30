-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafPush_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:45:03.909131+00:00
-- url     : https://prove2.me/submissions/f619b2d6-e67d-48ab-96d8-f19a6f947a43

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_0b.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPushPf
import Theorems.hex_c5.hex_45.Thm_LateralTheory_CohomologicalPurity_TubeCut_PushPf_goal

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
theorem _root_.solution : LeafPush := fun _ _ _ _ _ _ _ α _ _ f c' c hc' hc h => ⟨PushPf.bmap α, PushPf.goal α f c' c hc' hc h⟩
end LateralTheory.CohomologicalPurity.TubeCut
