-- Prove2me | solution 1 for GlobalTheory.Core.Rk.hsNormSq_add_le_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T11:18:35.287001+00:00
-- url     : https://prove2.me/submissions/063d5ed7-da58-48b1-bc56-18f24c26358e

import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Definitions.hex_80.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagSmall
import Definitions.hex_26.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FinrankLeRankOnAdd
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_73.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ExpQuarterMulExpQuarterLeTwo
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CorankOneIsEquivalenceOnRow
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CollSBound
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_4d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramPoincareHilbertSchmidtDeviationLeSplit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_10.hex_3b.Thm_Formalism_MainNotions_BesselShellMomentBounds_hsNormSq_eq
import Theorems.hex_1d.hex_ed.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_hsNormSq_eq
import Theorems.hex_1d.hex_55.Thm_Formalism_MainNotions_S_hsNormSq_eq
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 GlobalTheory.Core.Diag GlobalTheory.Core.Deg
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
namespace GlobalTheory.Core.Rk
theorem _root_.solution {Wp Wq : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (A B : Wq →L[ℂ] Wp) :
    hsNormSq (A + B) ≤ 3 / 2 * hsNormSq A + 3 * hsNormSq B := by
  rw [hsNormSq_eq, hsNormSq_eq, hsNormSq_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := norm_add_le (A (stdOrthonormalBasis ℂ Wq i)) (B (stdOrthonormalBasis ℂ Wq i))
  have h0 := norm_nonneg (A (stdOrthonormalBasis ℂ Wq i) + B (stdOrthonormalBasis ℂ Wq i))
  rw [ContinuousLinearMap.add_apply]
  nlinarith [sq_nonneg (‖A (stdOrthonormalBasis ℂ Wq i)‖ - 2 * ‖B (stdOrthonormalBasis ℂ Wq i)‖)]
end GlobalTheory.Core.Rk
