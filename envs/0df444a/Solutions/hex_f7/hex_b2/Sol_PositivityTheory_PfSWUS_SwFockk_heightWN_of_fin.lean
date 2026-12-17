-- Prove2me | solution 1 for PositivityTheory.PfSWUS.SwFockk.heightWN_of_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:31:47.626185+00:00
-- url     : https://prove2.me/submissions/a7844b81-1eb4-4c4e-ade6-c740e3492079

import Definitions.hex_0d.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_HWGlue
import Definitions.hex_97.hex_e9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_BlockHeightDeterminants_CompAtDet
import Definitions.hex_ae.hex_cf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_AlgebraMapEventually_LstdStd
import Definitions.hex_77.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_HeightWNOfFin
import Theorems.hex_8f.hex_49.Thm_PositivityTheory_PfSWUS_SwFockk_heightWN_of
import Theorems.hex_e8.hex_84.Thm_PositivityTheory_PfSWUS_SwsHeight_hwInf
import Theorems.hex_f6.hex_a3.Thm_PositivityTheory_PfSWUS_SwsLstd_lstdStd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.SwFockk
namespace PositivityTheory.PfSWUS.SwFockk
theorem _root_.solution (h : HWFin) : PositivityTheory.PfSWUS.SwMatch.HeightWN :=
  heightWN_of h PositivityTheory.PfSWUS.SwsHeight.hwInf PositivityTheory.PfSWUS.SwsLstd.lstdStd
end PositivityTheory.PfSWUS.SwFockk
