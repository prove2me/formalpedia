-- Prove2me | Theorems.hex_24.hex_40.Thm_GlobalTheory_ThKOrthCusp_core
-- name    : GlobalTheory.ThKOrthCusp.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:56:32.94657+00:00
-- url     : https://prove2.me/theorems/2440b39d-0f54-5c24-b201-35dd05e2e8ea
-- title:
--   Th KOrth Cusp: core
-- statement:
--   The Th KOrth Cusp construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftNonvanishing.lean#L41-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftNonvanishing.lean#L41-L109

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_bb.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalScaleHermitianFormStatement
import Definitions.hex_89.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolDataPairStatement
import Definitions.hex_41.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataWittFrameScaledStatement
import Definitions.hex_ca.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataSoWittFrameStatement
import Definitions.hex_e6.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermNonzeroVectorStatement
import Definitions.hex_74.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIsotropicVectorsStatement
import Definitions.hex_d7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicColumnsExtendWittStatement
import Definitions.hex_c3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAlongSubsetStatement
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicLinearCombinationConstStatement
import Definitions.hex_5b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicSubScalarMulStatement
import Definitions.hex_7d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftNonvanishing
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_6f.hex_5c.Thm_GlobalTheory_KSplit_core
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_LocalUnitSubgroupClosure_core
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_53.hex_a9.Thm_GlobalTheory_StdPar_UnipArch_core
import Theorems.hex_51.hex_31.Thm_GlobalTheory_SvNForm_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThKOrthCusp

theorem GlobalTheory.ThKOrthCusp.core {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (h : IsCMExt F E σ) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J)
    (hL : GlobalTheory.Published.LanglandsLemmaUnitary) {K : Subgroup (GAd σ J)} (hK : IsMaxCpt σ J K) {φ : GAd σ J → ℂ}
    (hφ : IsAut σ J K φ)
    (hline : ∀ x : Matrix (Fin n) (Fin 1) E, x ≠ 0 → Formalism.UG.cT (σ : E →+* E) x * J * x = 0 → IsConstTerm σ J x φ 0)
    (hblk : ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∀ S : Finset (Fin r),
      ¬ (∀ k ∈ S, ∀ i ≤ k, i ∈ S) → GlobalTheory.StdPar.IsCuspComp σ J X Y S K φ 0) :
    IsCuspidal σ J φ := by sorry
