-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.local_gluing_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:05:29.156707+00:00
-- url     : https://prove2.me/submissions/19ad1b26-d125-40b2-b45b-6b207d8175f9

import Mathlib
import Definitions.hex_5a.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueLocOfFibCount
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_OrthogonalProjections
import Definitions.hex_dd.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalGluingHolds
import Theorems.hex_b6.hex_bc.Thm_Formalism_L2_SG_Pf_Cnt_fibre_counting_holds
import Theorems.hex_69.hex_ed.Thm_Formalism_L2_SG_Pf_Cnt_glueLoc_of_fibCount


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
open Formalism.L2.SG.Pf.G6
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution : GlueLoc :=
  glueLoc_of_fibCount fibre_counting_holds
end Formalism.L2.SG.Pf.Cnt
