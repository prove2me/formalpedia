-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.glueExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:24:53.864952+00:00
-- url     : https://prove2.me/submissions/1c101cd2-ccac-4c47-b364-cd689fb60cdf

import Mathlib
import Definitions.hex_22.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsOfLocal
import Definitions.hex_9c.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsLatticeSpanO
import Definitions.hex_4f.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FamilyMeetHolds
import Definitions.hex_ad.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsOfBasis
import Theorems.hex_c5.hex_00.Thm_Formalism_L2_SG_Pf_G7_glueExists_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution (hloc : Formalism.L2.SG.Pf.G7.GlueLocal) : GlueExists :=
  Formalism.L2.SG.Pf.G7.glueExists_of_local hloc
end Formalism.L2.SG.Pf.Cnt
