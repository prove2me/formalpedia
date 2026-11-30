-- Prove2me | solution 1 for LateralTheory.Fin.BigCorner.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:05:08.98325+00:00
-- url     : https://prove2.me/submissions/4ee5c7ce-90ab-4e3d-b36c-0bbc1ca8760f

import Definitions.hex_42.hex_55.Def_Development_EtaleCohomology_DivisorCycles_BigCorner2
import Definitions.hex_bc.hex_48.Def_Development_EtaleCohomology_DivisorCycles_FinBigCorner
import Theorems.hex_62.hex_ba.Thm_LateralTheory_Fin_BigCorner_etale_big_corner_statement_holds_assembled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.BigCorner
namespace LateralTheory.Fin.BigCorner
theorem _root_.solution : LateralTheory.DivDb.BigCorner := etale_big_corner_statement_holds_assembled
end LateralTheory.Fin.BigCorner
