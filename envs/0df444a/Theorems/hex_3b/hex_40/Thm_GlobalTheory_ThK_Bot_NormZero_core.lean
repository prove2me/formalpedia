-- Prove2me | Theorems.hex_3b.hex_40.Thm_GlobalTheory_ThK_Bot_NormZero_core
-- name    : GlobalTheory.ThK.Bot.NormZero.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T05:21:04.072775+00:00
-- url     : https://prove2.me/theorems/3b400db5-1b48-5f16-a64d-7259cc8cbf51
-- title:
--   Norm Zero: core
-- statement:
--   The Norm Zero construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingSeesawIdentity.lean#L80-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingSeesawIdentity.lean#L80-L198

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_8a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlocksOfDiagCols
import Definitions.hex_c3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointGenericFibreRangeStatement
import Definitions.hex_24.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreconnectedInUnionAnalyticStatement
import Definitions.hex_61.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueLocalElementsStatement
import Definitions.hex_7b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactDoublingProductDecompStatement
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralDegenerateSectionHermStatement
import Definitions.hex_7e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainProductHaarLatticeStatement
import Definitions.hex_b5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionTheoryAnisotropicCompactQuotientStatement
import Definitions.hex_54.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDiagonalVanishingStatement
import Definitions.hex_51.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledHermitianSpaceSignatureStatement
import Definitions.hex_1f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterRestrictionCompatiblePairStatement
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticDoubledHermitian
import Definitions.hex_42.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataKfinX
import Definitions.hex_32.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupFixingSchwartz
import Definitions.hex_e9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicProperties
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalEmbeddingPreservesRationalPoints
import Definitions.hex_fb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingSeesawIdentity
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
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_6f.hex_5c.Thm_GlobalTheory_KSplit_core
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_LocalUnitSubgroupClosure_core
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_53.hex_a9.Thm_GlobalTheory_StdPar_UnipArch_core
import Theorems.hex_51.hex_31.Thm_GlobalTheory_SvNForm_core
import Theorems.hex_24.hex_40.Thm_GlobalTheory_ThKOrthCusp_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.NormZero
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}

theorem GlobalTheory.ThK.Bot.NormZero.core (hK : GlobalTheory.ThK.KP) {B : Base F E} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E}
    {om : Rep σ X W} {r s' r₁ s₁ : ℕ} (hP : IsPair B M χX χW om r s' r₁ s₁) (h0 : min r s' = 0) (h1 : min r₁ s₁ = 0)
    (hn : 1 ≤ n) (hnd : n < d) (X₂ : Spc F E (n + n)) (i : UA σ X.J × UA σ X.J →* UA σ X₂.J)
    (K₂ : Subgroup (UA σ X₂.J)) (hD : IsDbl B X X₂ i K₂) (hX₂ : X₂.IsHerm σ B (r + s') (s' + r))
    [MeasurableSpace (Fin n × Fin d → AF F)] [BorelSpace (Fin n × Fin d → AF F)] (m : Measure (Fin n × Fin d → AF F))
    (hm : m.IsAddHaarMeasure) (Φ : Fn F n d) (hΦ : Φ ∈ PolData B M) (hI : M.I om Φ = 0)
    (μ : Measure (⊤ : Subgroup (UA σ X.J))) (hμ : μ.IsHaarMeasure) :
    GlobalTheory.Cont.HolValueAt (zetaOn m om Φ i K₂ ⊤ μ) (((d : ℂ) - (n : ℂ)) / 2) 0 := by sorry
