-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.coordCovol_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:01:56.630757+00:00
-- url     : https://prove2.me/submissions/170325b3-b616-4395-9eda-8a0e3ee78a7c

import Mathlib
import Definitions.hex_40.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoordCovolOfCut
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_d2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXCV
import Definitions.hex_54.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoordCovolOf
import Theorems.hex_62.hex_c5.Thm_Formalism_L2_SG_Pf_NcReal_JX_cVal_prod
import Theorems.hex_f8.hex_4c.Thm_Formalism_L2_SG_Pf_NcReal_JX_coordCovol_of_cut
import Theorems.hex_a7.hex_3d.Thm_Formalism_L2_SG_Pf_NcReal_JX_kapSurj_holds
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
theorem solution (hL : KapLaw) (hN : NOfib) (hB : BlockCovol) : Formalism.L2.SG.Pf.LsNc5.CoordCovol := by
  exact coordCovol_of_cut hL kapSurj_holds hN hB (fun X u => cVal_prod X u)
