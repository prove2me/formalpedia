-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafFreeCokInj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:04:13.361477+00:00
-- url     : https://prove2.me/submissions/6ec0673f-47bb-4d2e-8ab0-33d208296b36

import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
import Definitions.hex_fc.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokInjPf
import Theorems.hex_ba.hex_9c.Thm_LateralTheory_CohomologicalPurity_leafFreeCokInj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution : LeafFreeCokInj := leafFreeCokInj
end LateralTheory.CohomologicalPurity
