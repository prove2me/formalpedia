-- Prove2me | solution 1 for CrystallineSemistableComparison.E.cupCls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:07:49.351277+00:00
-- url     : https://prove2.me/submissions/2d005013-22ff-4a72-b64c-74aa72de71a9

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_7e.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_CupLeib
import Theorems.hex_4c.hex_61.Thm_CrystallineSemistableComparison_P_cup_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH
namespace CrystallineSemistableComparison.E
theorem _root_.solution : CupCls := fun _ _ _ _ _ _ _ P _ _ _ h x y hx hy => CrystallineSemistableComparison.P.cup_cls P h x y hx hy
end CrystallineSemistableComparison.E
