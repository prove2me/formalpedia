-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.IntWittPf.integral_witt_almost_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:33:34.210552+00:00
-- url     : https://prove2.me/submissions/17eeaab0-f1bc-4aea-86bd-670288e1a0c4

import Mathlib
import Definitions.hex_9a.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittSt
import Definitions.hex_cc.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittAlg
import Definitions.hex_38.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXKfOrb
import Definitions.hex_0a.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittOEv
import Definitions.hex_41.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AlgWittAlt
import Definitions.hex_09.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittGS
import Definitions.hex_ea.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LamAEAlt
import Definitions.hex_e0.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TensTop
import Definitions.hex_1d.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWitt
import Theorems.hex_39.hex_2d.Thm_Formalism_L2_SG_Pf_NcX_IntWittPf_intWittAE_of
import Theorems.hex_f4.hex_5b.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_algWitt
import Theorems.hex_13.hex_3d.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hermDiag
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_SG_Pf_NcX_IntWittPf_lamAE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.IntWittPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain Filter
  Matrix Formalism.L2.SG.Pf.NcX.KfOrbPf Formalism.L2.SG.Pf.NcX.IntWittAlg
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.NcX.IntWittPf
theorem _root_.solution : Formalism.L2.SG.Pf.NcX.LocSBPf.IntWittAE :=
  intWittAE_of IntWittAlg.algWitt IntWittAlg.hermDiag lamAE
end Formalism.L2.SG.Pf.NcX.IntWittPf
