-- Prove2me | solution 1 for PositivityTheory.PfSWUS.HMass.oneVecBinaryMass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:32:25.721243+00:00
-- url     : https://prove2.me/submissions/976dfaff-d963-4698-a0a8-7717cfa6790b

import Definitions.hex_04.hex_2d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_SharpCount
import Definitions.hex_f0.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_MassTop
import Theorems.hex_de.hex_01.Thm_PositivityTheory_PfSWUS_HMass_oneVecBinaryMass_of
import Theorems.hex_c5.hex_89.Thm_PositivityTheory_PfSWUS_HMass_sharpCount


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.HMass
namespace PositivityTheory.PfSWUS.HMass
theorem _root_.solution : OneVecBinaryMass := oneVecBinaryMass_of sharpCount
end PositivityTheory.PfSWUS.HMass
