-- Prove2me | solution 2 for Formalism.L2.SG.Pf.NcReal.JX.NOf.nofib_of_fibQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:52:05.492163+00:00
-- url     : https://prove2.me/submissions/763dae36-6b54-4a59-b690-745d5a7bb0f7

import Mathlib
import Definitions.hex_1a.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAlg
import Definitions.hex_7c.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibRat
import Definitions.hex_29.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibPl
import Definitions.hex_8e.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_InvMulOfUnitri
import Definitions.hex_3e.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibLatF
import Definitions.hex_a4.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibLatB
import Definitions.hex_0a.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibOnto
import Definitions.hex_1e.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAsm
import Theorems.hex_ef.hex_5e.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_nofib_of_fib
import Theorems.hex_84.hex_6b.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_fibOnto_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf
theorem _root_.solution (hF : FibQ) : NOfib := by
  have hO : FibOnto := by first | exact @fibOnto_proof | exact @fibOnto_holds | exact @fibOnto_proved | exact @fibOnto | exact @FibOnto_holds | exact @fibOnto_of
  exact @nofib_of_fib hF hO
end Formalism.L2.SG.Pf.NcReal.JX.NOf
