-- Prove2me | solution 2 for Formalism.L2.SG.Pf.NcReal.JX.CovB.blockCovol_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:58:48.560855+00:00
-- url     : https://prove2.me/submissions/372ecf64-112a-4cfa-a07d-60d4056d40dc

import Mathlib
import Definitions.hex_74.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRb
import Definitions.hex_2f.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_TrDetPfH
import Definitions.hex_56.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RowBlockCovolOf
import Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
import Definitions.hex_4e.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRc
import Theorems.hex_38.hex_76.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_rowBlockCovol_holds
import Theorems.hex_29.hex_b6.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_blockCovol_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem _root_.solution : BlockCovol := blockCovol_of rowBlockCovol_holds
end Formalism.L2.SG.Pf.NcReal.JX.CovB
