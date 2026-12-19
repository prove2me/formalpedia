-- Prove2me | Theorems.hex_30.hex_5b.Thm_UpperTheory_cmul_smF_invariant_of_congruent_mul_T_pow
-- name    : UpperTheory.cmul_smF_invariant_of_congruent_mul_T_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:31:04.916341+00:00
-- url     : https://prove2.me/theorems/305b3348-8655-5837-accf-f21de69cc03b
-- title:
--   Upper Theory: cmul sm F invariant of congruent mul T pow
-- statement:
--   The Upper Theory construction uses the cmul sm F invariant of congruent mul T pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/CmulSmFInvariantOfCongruentMulTPow.lean#L39-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/CmulSmFInvariantOfCongruentMulTPow.lean#L39-L78

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_ea.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_SmoothedEisensteinCongrOfModEq
import Definitions.hex_93.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_SmoothedEisensteinCoeffShiftSecondIndex
import Definitions.hex_4d.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_CmulSmFInvariantOfCongruentMulTPow
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_10.hex_4d.Thm_Formalism_MainNotions_BridgeLemma_cmul
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_df.hex_87.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_cmul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L

theorem UpperTheory.cmul_smF_invariant_of_congruent_mul_T_pow :
    ∀ {K : Type} [Field K] [CharZero K] (ζ : K) (l L N : ℕ) (x : ZMod N) (c d w M : ℕ) [NeZero M], 0 < N → 0 < l → ζ ^ (N * l ^ L) = 1 → N * l ^ L ∣ M → ∀ (b : ℕ) (g g' : SL(2, ℤ)), Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) g' = Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) (g * ModularGroup.T ^ b) → ∀ i : ℕ, cmul (smF (c : ℤ) (w + 1) (N * l ^ L) ζ (en g' 0 0 * ((N : ℤ) + (x.val : ℤ) * (topT l L N : ℤ) * (l : ℤ) ^ L)) ((N : ℤ) ^ 2 * en g' 0 1)) (smF (d : ℤ) 1 (N * l ^ L) ζ (en g' 0 0 * (topT l L N : ℤ) * (l : ℤ) ^ L + en g' 1 0) ((N : ℤ) * en g' 1 1)) (l ^ L * i) = cmul (smF (c : ℤ) (w + 1) (N * l ^ L) ζ (en g 0 0 * ((N : ℤ) + (x.val : ℤ) * (topT l L N : ℤ) * (l : ℤ) ^ L)) ((N : ℤ) ^ 2 * en g 0 1)) (smF (d : ℤ) 1 (N * l ^ L) ζ (en g 0 0 * (topT l L N : ℤ) * (l : ℤ) ^ L + en g 1 0) ((N : ℤ) * en g 1 1)) (l ^ L * i) := by sorry
