-- Prove2me | solution 1 for LateralTheory.Fin.Rep.etale_representation_realization_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:05:06.550709+00:00
-- url     : https://prove2.me/submissions/328d6d35-fd53-444b-97b1-1e4327486408

import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
import Definitions.hex_f6.hex_66.Def_Development_EtaleCohomology_DivisorCycles_FinRep
import Theorems.hex_4c.hex_4e.Thm_LateralTheory_DivDb_RepPf_Rep_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.Rep
namespace LateralTheory.Fin.Rep
theorem _root_.solution : LateralTheory.DivDb.Rep := by
  apply LateralTheory.DivDb.RepPf.Rep_of
end LateralTheory.Fin.Rep
