-- Prove2me | solution 2 for Formalism.L2.SG.Closed.RealBracket_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:04.958026+00:00
-- url     : https://prove2.me/submissions/2ab7e63a-60d1-41e2-9a13-fbd10b147b12

import Definitions.hex_d8.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_RealBracketHolds
import Definitions.hex_ab.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXCR
import Definitions.hex_54.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoordCovolOf
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
import Definitions.hex_e5.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NofibOf
import Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
import Definitions.hex_b7.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RefNBoxOf
import Definitions.hex_27.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PjFrameRow
import Definitions.hex_90.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibFibC
import Definitions.hex_4e.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRc
import Definitions.hex_1e.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_RealBracketOfRowBlock
import Theorems.hex_ba.hex_1c.Thm_Formalism_L2_SG_Closed_CovolRef_holds
import Theorems.hex_c5.hex_6c.Thm_Formalism_L2_SG_Closed_RealBracket_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
open Formalism.L2.SG.Pf.NcReal.JX
variable [Fact PI.AprimeInfW.GaugeVolUD] [Fact Formalism.L2.SG.Pf.WB.RhsWLim]
namespace Formalism.L2.SG.Closed
theorem _root_.solution (hNL : NOfibLat) (hRB : CovB.RowBlockCovol) :
    Formalism.L2.SG.Pf.NcReal.RealBracket :=
  RealBracket_holds (CovolRef_holds hNL hRB)
end Formalism.L2.SG.Closed
