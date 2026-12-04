-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.glueExists_of_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:39.535935+00:00
-- url     : https://prove2.me/submissions/b24633a7-2be0-4476-a534-8966dd0abefe

import Mathlib
import Definitions.hex_de.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsOfLastDual
import Definitions.hex_18.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FamilyDualHolds
import Definitions.hex_f3.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsOfLast
import Theorems.hex_82.hex_a6.Thm_Formalism_L2_SG_Pf_Cnt_glueExists_of_last_dual
import Theorems.hex_32.hex_9e.Thm_Formalism_L2_SG_Pf_GluingBases_family_dual_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution (hL : Formalism.L2.SG.Pf.GluingBases.LastUnit) : GlueExists :=
  glueExists_of_last_dual hL Formalism.L2.SG.Pf.GluingBases.family_dual_holds
end Formalism.L2.SG.Pf.Cnt
