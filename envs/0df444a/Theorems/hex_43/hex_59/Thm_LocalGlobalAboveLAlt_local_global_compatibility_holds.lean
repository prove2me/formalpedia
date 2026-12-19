-- Prove2me | Theorems.hex_43.hex_59.Thm_LocalGlobalAboveLAlt_local_global_compatibility_holds
-- name    : LocalGlobalAboveLAlt.local_global_compatibility_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:18:23.014635+00:00
-- url     : https://prove2.me/theorems/43592614-bc24-54a0-9084-0b9cb4b01371
-- title:
--   Local Global Above LAlt: local global compatibility holds
-- statement:
--   The Local Global Above LAlt construction uses the local global compatibility holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/LocalGlobalCompatibilityHolds.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/LocalGlobalCompatibilityHolds.lean#L8-L10

import Definitions.hex_40.hex_e9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransferOfLift
import Definitions.hex_3f.hex_ec.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriBaseChangeOfWbcOfLocalLanglandsGL
import Definitions.hex_6d.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalCompatibilityHolds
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

theorem LocalGlobalAboveLAlt.local_global_compatibility_holds (hW : WBC) (hG : GlobalTheory.Published.GaloisRepOfPolarizedCuspidal) (hB : GlobalTheory.Published.DeRhamPotSemistable)
    (hL : GlobalTheory.Published.LocalLanglandsGL) (hJ : GlobalTheory.Published.JacquetShalikaRigidity) : LocalGlobalSubnormal := by sorry
