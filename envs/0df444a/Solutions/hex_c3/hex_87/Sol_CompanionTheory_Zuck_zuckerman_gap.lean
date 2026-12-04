-- Prove2me | solution 1 for CompanionTheory.Zuck.zuckerman_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:49:02.395289+00:00
-- url     : https://prove2.me/submissions/88961fda-8477-4336-a42e-2ccd8bdce561

import Definitions.hex_f9.hex_c1.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanIngredients
import Definitions.hex_0a.hex_ed.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanLibraryBounds
import Definitions.hex_7f.hex_34.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_Bridge
import Definitions.hex_8c.hex_0e.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanGapSmall
import Theorems.hex_3b.hex_49.Thm_CompanionTheory_Zuck_zuckerman_gap_small
import Theorems.hex_55.hex_78.Thm_CompanionTheory_Zuck_thr_le
import Theorems.hex_13.hex_07.Thm_CompanionTheory_Zuck_zuckG_of_sm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Zuck
namespace CompanionTheory.Zuck
theorem _root_.solution : BranchingSupport.ZuckG := zuckG_of_sm (fun _ hn ε => thr_le hn ε) zuckerman_gap_small
end CompanionTheory.Zuck
