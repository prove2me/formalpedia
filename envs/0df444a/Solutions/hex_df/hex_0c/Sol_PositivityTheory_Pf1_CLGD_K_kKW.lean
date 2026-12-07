-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.kKW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:33:47.831012+00:00
-- url     : https://prove2.me/submissions/bc615e21-3df9-4443-b719-ccd9ad4e0de8

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_bc.hex_e1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChangeLifts_SplitLift
import Definitions.hex_d4.hex_b8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_NotRealComplex
import Theorems.hex_76.hex_f7.Thm_PositivityTheory_Pf1_CLGD_K_LKW_wbc_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
namespace PositivityTheory.Pf1.CLGD.K
theorem _root_.solution : UpperTheory.CBC.LitCBC2 → WBC := LKW.wbc_of
end PositivityTheory.Pf1.CLGD.K
