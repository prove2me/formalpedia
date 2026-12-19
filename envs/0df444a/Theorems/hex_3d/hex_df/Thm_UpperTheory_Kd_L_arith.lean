-- Prove2me | Theorems.hex_3d.hex_df.Thm_UpperTheory_Kd_L_arith
-- name    : UpperTheory.Kd.L.arith
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T18:20:15.682106+00:00
-- url     : https://prove2.me/theorems/3ddfe702-2b98-5bda-ab98-2c5b5d7bb15c
-- title:
--   L: arith
-- statement:
--   The L construction uses the arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/TwistColumnZero.lean#L140-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/TwistColumnZero.lean#L140-L308

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_ce.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSLMapMulInvMem
import Definitions.hex_e1.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTraceStatement
import Definitions.hex_17.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_MemClosureOfIsIntegral
import Definitions.hex_3f.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_SpecialLinearMulApplyZeroZero
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_OrderOfTranslationMod
import Definitions.hex_ea.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_SmoothedEisensteinCongrOfModEq
import Definitions.hex_22.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_RingHomApplySmoothedEisensteinCoeff
import Definitions.hex_08.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_SmoothedEisensteinRootPow
import Definitions.hex_93.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_SmoothedEisensteinCoeffShiftSecondIndex
import Definitions.hex_95.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_CardFiberReductionEqTotient
import Definitions.hex_ba.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_SumLevelSubgroupModEqSmulSumReps
import Definitions.hex_19.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_CongruenceActionInvariant
import Definitions.hex_a1.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_TwistedEisensteinPieceTrivialCharacterEq
import Definitions.hex_af.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_InZlClosedAddMulAndCyclotomicGaloisStable
import Definitions.hex_4e.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_IsPrimitiveRootEOmAndPowCompatible
import Definitions.hex_48.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_RepMApplyZtEqPowRedTop
import Definitions.hex_4d.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_CmulSmFInvariantOfCongruentMulTPow
import Definitions.hex_f4.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_Gamma0DiamondActionEq
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_PieceTLevelRaiseEqVp
import Definitions.hex_1a.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_PieceTDetFiberEqPieceTRootPow
import Definitions.hex_35.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_TwistColumnZero
import Theorems.hex_4a.hex_94.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Far_arith
import Theorems.hex_88.hex_41.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_arith
import Theorems.hex_23.hex_9b.Thm_Formalism_G0_TypeIIUpP_arith
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_b2.hex_5f.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_arith
import Theorems.hex_c5.hex_2a.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_arith
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_GWComplex_arith
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_4e.hex_c0.Thm_PI_LocMassTypW_arith
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e2.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_Y_LeviFormQuadraticSums_arith
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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
noncomputable section

theorem UpperTheory.Kd.L.arith :
    ∀ (l : ℕ) [Fact l.Prime] (N : ℕ) [NeZero N] (w : ℕ), 1 ≤ w → ∃ κ : ℚ, κ ≠ 0 ∧ ∃ L₀ : ℕ, ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [CharZero Ω] (ε : Ω →+* ℂ) (c d : ℕ) (gm : (ZMod l)ˣ → SL(2, ℤ)), Par l N c d gm → ∀ (x : ZMod N) (m n : ℕ), 1 ≤ m → ∀ R, IsReps N l (topMu l n m N) R → ∀ (z : (ZMod (l ^ (m + n)))ˣ), (∀ r : ℚ, InZl ε l (m + n) (Fsum ε l n m N x c d w gm R z r)) ∧ (L₀ ≤ m + n → ∀ (i : ℕ) (F' : Ω), IsNT ε l (m + n) m (Fsum ε l n m N x c d w gm R z (i : ℚ)) F' → ∀ (β : ℕ) (t a : ℤ), (a : ZMod N) = ((en (gm 1) 0 0 : ℤ) : ZMod N) → β ≡ (z : ZMod (l ^ (m + n))).val [MOD l ^ m] → (β : ZMod N) = 1 → (l : ℤ) ^ m * t ≡ 1 [ZMOD N] → ∃ E : Ω, InZl ε l m E ∧ F' = (κ : Ω) * (l : Ω) ^ m * toQ (l ^ m) (pieceT N l m m (w + 2) (1 : DirichletCharacter Ω (l ^ m)) (c : ℤ) (d : ℤ) ((x.val : ℤ) * a * t, 0) (a * t, 0) (eOm ε (1 / ((N : ℚ) * (l : ℚ) ^ m)) ^ β) ((unitSet l m).filter fun γ => (γ : Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))).det = 1)) i + (l : Ω) ^ n * E) := by sorry
