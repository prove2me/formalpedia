-- Prove2me | solution 1 for GlobalTheory.KernelHalf.L_le_La
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:46:58.651116+00:00
-- url     : https://prove2.me/submissions/07ee7719-6408-48d9-b4a3-cfd92dc4cca8

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_ac.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqTwoMul
import Definitions.hex_bc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormConjVacuumEqRankProductMulStatement
import Definitions.hex_1a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ErrorUnitExponentialEstimate
import Definitions.hex_9b.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantTenthStatement
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantEleventhStatement
import Definitions.hex_a5.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantTwelfthStatement
import Definitions.hex_a7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogMetricGeneratorEqMeanPeriodStatement
import Definitions.hex_ee.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyStandardLatticesEqBaseVectorStatement
import Definitions.hex_2b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelConstantExponentsFiniteStatement
import Definitions.hex_c4.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumDatumNumbersEqHostOfCompatibleStatement
import Definitions.hex_39.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamIpAtNonneg
import Definitions.hex_a8.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeWordLocalConstants
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_03.hex_e4.Thm_GlobalTheory_ColNorms_NumMean_one_le_rd
import Theorems.hex_77.hex_4e.Thm_GlobalTheory_ColNorms_NumMean_two_le_b
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open scoped ComplexOrder
open GlobalTheory GlobalTheory.KernelHalf
open GlobalTheory.ColNorms GlobalTheory.ColNorms.NumMean
namespace GlobalTheory.KernelHalf
theorem _root_.solution (N : NumDatum) : N.sc.L ≤ N.La := by
  have hb := two_le_b N.sc
  have hx := N.sc.one_lt_alt
  have hrd := one_le_rd N
  have h1 : N.sc.b ≤ N.sc.a := by
    unfold Scale.a
    exact le_mul_of_one_le_left (by linarith) hx.le
  have h2 : N.sc.a ≤ N.sc.a * N.rd := le_mul_of_one_le_right (by linarith) hrd
  calc N.sc.L = Real.log (Real.exp N.sc.L) := (Real.log_exp _).symm
    _ ≤ Real.log (N.sc.a * N.rd) := Real.log_le_log (Real.exp_pos _) (h1.trans h2)
    _ = N.La := rfl
end GlobalTheory.KernelHalf
