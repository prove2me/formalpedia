-- Prove2me | solution 1 for GlobalTheory.EX.WinLow.pi_le_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:16:02.181428+00:00
-- url     : https://prove2.me/submissions/11414196-1aae-4761-876b-b7f95ea6134c

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_c6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostBoundsTwoMulRpowLogSqLe
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTopCountLeConstMulLog
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_5f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DimVRowPos
import Theorems.hex_3f.hex_6f.Thm_Formalism_BasicNotions_factRd
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_56.hex_a9.Thm_Formalism_HC_HostRaw_d_notMem_small
import Theorems.hex_a1.hex_5f.Thm_Formalism_HC_HostRaw_two_mem_small


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.WinLow
open Formalism.MainNotions.StandardLattice Finset
namespace GlobalTheory.EX.WinLow
theorem _root_.solution {R : Ranks} (H : Host R) : Real.pi ≤ H.v := by
  have hd2 : H.d ≠ 2 := fun h => H.d_notMem_small (h ▸ H.two_mem_small)
  have hd3 : 3 ≤ H.d := by have := H.d_prime.two_le; omega
  have hd : (3 : ℝ) ≤ H.d := by exact_mod_cast hd3
  have he : (2 : ℝ) ≤ R.e := by exact_mod_cast H.two_le_e
  have hB : (2 : ℝ) ^ (-(R.e : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hlo : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ((R.e : ℝ) + 1 - (2 : ℝ) ^ (-(R.e : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hs : 8 / 5 ≤ Real.sqrt (H.d : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have h8 : 32 / 5 ≤ H.rdE := by
    refine le_trans ?_ (factRd R H).1
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at hlo
    nlinarith
  have := Real.pi_lt_d2
  unfold Host.v
  linarith
end GlobalTheory.EX.WinLow
