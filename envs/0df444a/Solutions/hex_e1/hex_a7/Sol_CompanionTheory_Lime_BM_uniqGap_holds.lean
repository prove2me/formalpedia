-- Prove2me | solution 1 for CompanionTheory.Lime.BM.uniqGap_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:29:54.92239+00:00
-- url     : https://prove2.me/submissions/0fab2b45-cdba-4c27-b649-5bbbf96fad99

import Definitions.hex_6f.hex_12.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_UniqGapOfBmu
import Definitions.hex_c7.hex_1d.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGapAlt
import Definitions.hex_88.hex_a9.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfGapHyp
import Theorems.hex_20.hex_2d.Thm_CompanionTheory_Bmu_besselMapUniqGap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM
open Formalism.BasicNotions
namespace CompanionTheory.Lime.BM
theorem _root_.solution : UniqGap := CompanionTheory.Bmu.besselMapUniqGap
end CompanionTheory.Lime.BM
