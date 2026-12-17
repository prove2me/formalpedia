-- Prove2me | solution 2 for GlobalTheory.LevelPrimeUpper.arith
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:37:11.781719+00:00
-- url     : https://prove2.me/submissions/f2b50d1f-7810-4337-a089-c1b8f88323ef

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_9a.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VanishingGramTermsBoundParams
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdmissibleRanksAllMembers
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
import Definitions.hex_8d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EventuallyConstructedPointHostSizeNumerical
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BinaryHermitianFormRepresentsTotallyPositive
import Definitions.hex_2f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FdegHCRowsMulSuperfactorialLeVandermondeStatement
import Definitions.hex_e9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CloudAddNodeLeTenBaseSizeStatement
import Definitions.hex_d5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceUpperBoundAllMembers
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_4a.hex_94.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Far_arith
import Theorems.hex_88.hex_41.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_arith
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_23.hex_9b.Thm_Formalism_G0_TypeIIUpP_arith
import Theorems.hex_b2.hex_5f.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_arith
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_c5.hex_2a.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_arith
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_4e.hex_c0.Thm_PI_LocMassTypW_arith
import Theorems.hex_e2.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_Y_LeviFormQuadraticSums_arith

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelPrimeUpper
open Formalism.MainNotions.StandardLattice Finset
theorem _root_.solution (f k m LL lv l2v SL lg S5 S6 X : ℝ) (hf : 1 ≤ f) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hmk : 100 * m ^ 2 ≤ k) (hL : 1 ≤ LL) (hlv : lv ≤ LL) (hl2v : 0 ≤ l2v) (hSL : SL ≤ f * m)
    (hlg : lg ≤ 18 * LL) (hS5 : S5 ≤ 0) (hS6 : S6 ≤ f * ((k * m + m ^ 2) * (LL + 3)))
    (hX : f * k * X = f * ((m - 1) * k + m * (m - 1) / 2) * lv - f * ((m - 1) / 2) * l2v + SL +
      f * (m * (2 * k + m - 1) / 2) * lg + f * S5 + S6) :
    X + 1 / (f * k) ≤ 25 * m * LL := by
  have hfk : 0 < f * k := by positivity
  have hLL0 : 0 ≤ LL := by linarith
  have b1 : f * ((m - 1) * k + m * (m - 1) / 2) * lv ≤ f * ((m - 1) * k + m * (m - 1) / 2) * LL :=
    mul_le_mul_of_nonneg_left hlv (mul_nonneg (by linarith) (by nlinarith))
  have b2 : 0 ≤ f * ((m - 1) / 2) * l2v := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hl2v
  have b4 : f * (m * (2 * k + m - 1) / 2) * lg ≤ f * (m * (2 * k + m - 1) / 2) * (18 * LL) :=
    mul_le_mul_of_nonneg_left hlg (mul_nonneg (by linarith) (by nlinarith))
  have b5 : f * S5 ≤ 0 := by nlinarith
  have p1 : m ^ 2 * LL ≤ k * LL / 100 := by nlinarith
  have p2 : k * m ≤ k * m * LL := by nlinarith [mul_pos (by linarith : (0:ℝ) < k) (by linarith : (0:ℝ) < m)]
  have p3 : m ≤ m * LL := by nlinarith
  have p6 : k ≤ k * LL := by nlinarith
  have p5 : 1 ≤ m * k * LL := by
    have : 1 ≤ m * k := by nlinarith
    nlinarith
  have poly : ((m - 1) * k + m * (m - 1) / 2) * LL + m + (m * (2 * k + m - 1) / 2) * (18 * LL) +
      ((k * m + m ^ 2) * (LL + 3)) + 1 ≤ 25 * m * LL * k := by nlinarith
  have key : f * k * X + 1 ≤ 25 * m * LL * (f * k) := by
    rw [hX]
    have := mul_le_mul_of_nonneg_left poly (by linarith : (0:ℝ) ≤ f)
    nlinarith
  have e : X + 1 / (f * k) = (f * k * X + 1) / (f * k) := by field_simp
  rw [e, div_le_iff₀ hfk]; linarith
