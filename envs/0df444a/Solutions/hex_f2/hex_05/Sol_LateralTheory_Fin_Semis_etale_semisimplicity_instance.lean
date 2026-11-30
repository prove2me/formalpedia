-- Prove2me | solution 1 for LateralTheory.Fin.Semis.etale_semisimplicity_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:59:21.169063+00:00
-- url     : https://prove2.me/submissions/63aaad7a-17a8-40b1-95b4-a3ed132eae97

import Definitions.hex_a3.hex_22.Def_Development_EtaleCohomology_DivisorCycles_SemisPf
import Definitions.hex_5e.hex_2d.Def_Development_EtaleCohomology_DivisorCycles_FinSemis
import Theorems.hex_5f.hex_d9.Thm_LateralTheory_DivDb_SemisPf_Semis_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.Semis
namespace LateralTheory.Fin.Semis
theorem _root_.solution : LateralTheory.DivDb.Semis := by
  apply LateralTheory.DivDb.SemisPf.Semis_of
end LateralTheory.Fin.Semis
