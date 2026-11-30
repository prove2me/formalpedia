-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.LeafPB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:59:28.548582+00:00
-- url     : https://prove2.me/submissions/57d77b66-ce10-425e-88cb-8fde05273592

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
import Theorems.hex_89.hex_83.Thm_LateralTheory_CohomologicalPurity_Thom_leafPBCmp_of
import Theorems.hex_12.hex_58.Thm_P2M_LateralTheory_CohomologicalPurity_Thom_LeafPB_of__a1622a94c28c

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution (hGeo : LeafGeo) (hMap : LeafPBMap) (hAff : LeafAffEqv) : LeafPB :=
  LeafPB_of' hGeo (leafPBCmp_of hMap hAff)
end LateralTheory.CohomologicalPurity.Thom
