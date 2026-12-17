-- Prove2me | solution 1 for PositivityTheory.PfSWUS.HMass.siegelDensitiesLowA_of_sch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:08:03.304799+00:00
-- url     : https://prove2.me/submissions/a83c73d9-7f40-4c83-b386-ed0d95d040e1

import Definitions.hex_f0.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_MassTop
import Definitions.hex_70.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_OneVecBinary
import Definitions.hex_3c.hex_0a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_ChapterA
import Theorems.hex_10.hex_c6.Thm_PositivityTheory_PfSWUS_HMass_siegelDensitiesLowA_of_leaves
import Theorems.hex_41.hex_a9.Thm_PositivityTheory_Rg_Mass_oneVecBinary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.PfSWUS.HMass
theorem _root_.solution (hB : PositivityTheory.PfSWUS.HMass.SchwartzDensInf) :
    PositivityTheory.PfSWUS.HMass.SiegelDensitiesLowA :=
  PositivityTheory.PfSWUS.HMass.siegelDensitiesLowA_of_leaves PositivityTheory.Rg.Mass.oneVecBinary hB
end PositivityTheory.PfSWUS.HMass
