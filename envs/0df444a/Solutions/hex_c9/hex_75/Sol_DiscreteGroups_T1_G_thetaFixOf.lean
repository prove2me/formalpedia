-- Prove2me | solution 1 for DiscreteGroups.T1.G.thetaFixOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T04:10:56.072352+00:00
-- url     : https://prove2.me/submissions/74b43f75-4c51-4ced-8a0a-3209b226ef7c

import Definitions.hex_42.hex_f7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ThetaFixOfOfMult
import Definitions.hex_56.hex_97.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IsDiscreteOfNorm
import Definitions.hex_56.hex_20.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UnitOf
import Definitions.hex_d8.hex_2b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CuspidalMultiplicityOne
import Definitions.hex_01.hex_77.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ThetaFixTop
import Theorems.hex_92.hex_80.Thm_DiscreteGroups_T1_G_thetaFixOf_of_mult
import Theorems.hex_31.hex_6f.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_SZ_T1
import Theorems.hex_d2.hex_12.Thm_PositivityTheory_jumpWindows_cuspidalMultiplicityOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
namespace DiscreteGroups.T1.G
theorem _root_.solution : PositivityTheory.Rg.BcB.Desc.ThetaFixOf := thetaFixOf_of_mult PositivityTheory.jumpWindows.cuspidalMultiplicityOne
end DiscreteGroups.T1.G
