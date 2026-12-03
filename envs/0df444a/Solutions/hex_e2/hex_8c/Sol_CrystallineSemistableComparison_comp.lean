-- Prove2me | solution 1 for CrystallineSemistableComparison.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:48:44.899801+00:00
-- url     : https://prove2.me/submissions/da80b052-950f-4f7b-aadc-42e0cdcd6614

import Mathlib
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_CompGood
import Definitions.hex_21.hex_ee.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_CompactSpaceOfIsProjOver
import Definitions.hex_bb.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_Geo
import Theorems.hex_fe.hex_8d.Thm_CrystallineSemistableComparison_compGood
import Theorems.hex_7b.hex_cc.Thm_CrystallineSemistableComparison_compSm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution : ModelComponents := fun l _ K _ ↦ ⟨compSm l K, compGood l K⟩
end CrystallineSemistableComparison
