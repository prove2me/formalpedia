-- Prove2me | solution 2 for P2M_Formalism_L2_SG_Pf_NcReal_JX_CovB_CovolumeSpans_aaD_ne_zero__29e7a20f9912
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:40:58.871324+00:00
-- url     : https://prove2.me/submissions/97f6c804-cdd1-4155-b783-3c2141f041d8

import Mathlib
import Definitions.hex_12.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FinrankSpanLb
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_6f.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_BaseLatticeLe
import Theorems.hex_3f.hex_26.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_IntG_ddS_ne_zero
import Theorems.hex_f9.hex_e7.Thm_PI_ScalarPairDr_W_ddS_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.SplitPrimeNormLemmas.IntG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
theorem _root_.solution (b : Fin D.R.rS) : aaD D b ≠ 0 := by
  unfold aaD
  exact zpow_ne_zero _ ddS_ne_zero
end Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
