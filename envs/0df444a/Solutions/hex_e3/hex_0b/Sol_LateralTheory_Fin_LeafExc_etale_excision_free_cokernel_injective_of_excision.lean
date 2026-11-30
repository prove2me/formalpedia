-- Prove2me | solution 1 for LateralTheory.Fin.LeafExc.etale_excision_free_cokernel_injective_of_excision
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:05:53.76634+00:00
-- url     : https://prove2.me/submissions/134672b3-fb09-4b43-be19-a5a1f4427280

import Definitions.hex_0c.hex_d1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcIdentPf
import Definitions.hex_d8.hex_3d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcDegPf
import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Definitions.hex_fc.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokInjPf
import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
import Definitions.hex_51.hex_3e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSurjGeoPf
import Definitions.hex_4e.hex_0f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafInjGeoPf
import Definitions.hex_6a.hex_6f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSheafCut
import Definitions.hex_fc.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPf
import Definitions.hex_14.hex_a6.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafExc
import Theorems.hex_ea.hex_7c.Thm_LateralTheory_CohomologicalPurity_LeafFreeCokInj_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafExc
namespace LateralTheory.Fin.LeafExc
theorem _root_.solution : LateralTheory.CohomologicalPurity.LeafFreeCokInj := by
  apply LateralTheory.CohomologicalPurity.LeafFreeCokInj_of
end LateralTheory.Fin.LeafExc
