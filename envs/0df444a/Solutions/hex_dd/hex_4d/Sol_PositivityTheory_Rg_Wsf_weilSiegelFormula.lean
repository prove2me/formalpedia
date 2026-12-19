-- Prove2me | solution 1 for PositivityTheory.Rg.Wsf.weilSiegelFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T06:58:42.424246+00:00
-- url     : https://prove2.me/submissions/25d43724-c585-47b6-a416-7dcb0a7e6d13

import Definitions.hex_d8.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_HeadOfSiegel
import Definitions.hex_a2.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_SiegelDeg
import Definitions.hex_e1.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_WeilSiegelFormula
import Theorems.hex_25.hex_60.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Deg_siegelDeg
import Theorems.hex_0e.hex_f3.Thm_PositivityTheory_PfWsf_Top_head_of_deg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.Rg.Wsf
theorem _root_.solution : GlobalTheory.Published.WeilSiegelFormula :=
  PositivityTheory.PfWsf.Top.head_of_deg GlobalTheory.CompanionTheory.WeilSiegel.Deg.siegelDeg
end PositivityTheory.Rg.Wsf
