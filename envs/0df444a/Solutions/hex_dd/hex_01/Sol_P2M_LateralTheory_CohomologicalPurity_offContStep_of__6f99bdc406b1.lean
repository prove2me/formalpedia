-- Prove2me | solution 1 for P2M_LateralTheory_CohomologicalPurity_offContStep_of__6f99bdc406b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:24.356815+00:00
-- url     : https://prove2.me/submissions/6582ed2c-350e-4d32-84ac-7af87d2ddf8c

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
import Theorems.hex_07.hex_c5.Thm_LateralTheory_CohomologicalPurity_offContStep_of
import Theorems.hex_bd.hex_7c.Thm_LateralTheory_CohomologicalPurity_offContMV_of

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
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (hL : OffContLoc) (hE : OffExcMV) (hC : OffChaseMV) : OffContStep :=
  offContStep_of hL (offContMV_of hE hC)
end LateralTheory.CohomologicalPurity
