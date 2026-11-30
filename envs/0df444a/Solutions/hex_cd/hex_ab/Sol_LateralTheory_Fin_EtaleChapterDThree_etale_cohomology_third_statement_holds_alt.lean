-- Prove2me | solution 1 for LateralTheory.Fin.EtaleChapterDThree.etale_cohomology_third_statement_holds_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:16:10.465965+00:00
-- url     : https://prove2.me/submissions/33c799b3-edb3-4568-bbd5-81b336308ab4

import Definitions.hex_71.hex_a2.Def_Development_EtaleCohomology_EtaleSheaves_ValSuccAbove
import Definitions.hex_35.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleCohomologyThirdStatementHolds
import Theorems.hex_dd.hex_7c.Thm_LateralTheory_E_t_D3Cut_goal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleChapterDThree
namespace LateralTheory.Fin.EtaleChapterDThree
theorem _root_.solution : LateralTheory.E.EtaleChapterDThree := by
  apply LateralTheory.E.t_D3Cut.goal
end LateralTheory.Fin.EtaleChapterDThree
