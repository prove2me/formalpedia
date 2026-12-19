-- Prove2me | solution 1 for LocalGlobalAboveLAlt.temperedness_transfer_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T10:01:32.848221+00:00
-- url     : https://prove2.me/submissions/51d8dfc9-122e-4e0d-810f-e39558e69d2e

import Definitions.hex_40.hex_e9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransferOfLift
import Definitions.hex_3f.hex_ec.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriBaseChangeOfWbcOfLocalLanglandsGL
import Definitions.hex_6d.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalCompatibilityHolds
import Theorems.hex_9d.hex_19.Thm_LocalGlobalAboveLAlt_temperedness_transfer_of_lift
import Theorems.hex_80.hex_17.Thm_PositivityTheory_Pf1_CLGD_K_main_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LocalGlobalAboveLAlt
open PositivityTheory.Pf1.CLGD.K
namespace LocalGlobalAboveLAlt
theorem _root_.solution (hW : WBC) (hG : GlobalTheory.Published.GaloisRepOfPolarizedCuspidal) (hB : GlobalTheory.Published.DeRhamPotSemistable)
    (hL : GlobalTheory.Published.LocalLanglandsGL) (hJ : GlobalTheory.Published.JacquetShalikaRigidity) : TemperednessTransfer :=
  temperedness_transfer_of_lift (main_holds hW hG hB hL hJ)
end LocalGlobalAboveLAlt
