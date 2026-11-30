-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafFreeCok_of_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:41:31.641859+00:00
-- url     : https://prove2.me/submissions/7b3b57f7-9bb5-4c98-909f-a3562dbef34f

import Definitions.hex_04.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPf
import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
import Theorems.hex_ac.hex_27.Thm_LateralTheory_CohomologicalPurity_leafFreeCokSurj
import Theorems.hex_f5.hex_1d.Thm_LateralTheory_CohomologicalPurity_LeafFreeCok_of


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
open LateralTheory LateralTheory.CohomologicalPurity
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (hI : LeafFreeCokInj) : LeafFreeCok := LeafFreeCok_of leafFreeCokSurj hI
end LateralTheory.CohomologicalPurity
