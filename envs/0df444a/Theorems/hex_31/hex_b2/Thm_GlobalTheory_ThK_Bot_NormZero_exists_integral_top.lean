-- Prove2me | Theorems.hex_31.hex_b2.Thm_GlobalTheory_ThK_Bot_NormZero_exists_integral_top
-- name    : GlobalTheory.ThK.Bot.NormZero.exists_integral_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T05:21:03.133257+00:00
-- url     : https://prove2.me/theorems/31b2fdfd-c610-50c6-8395-4a44a0a24b4a
-- title:
--   Norm Zero: exists integral top
-- statement:
--   The Norm Zero construction uses the exists integral top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingSeesawIdentity.lean#L65-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingSeesawIdentity.lean#L65-L78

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

theorem GlobalTheory.ThK.Bot.NormZero.exists_integral_top {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure (⊤ : Subgroup G)) [μ.IsHaarMeasure]
    (ν : Measure G) [ν.IsHaarMeasure] : ∃ c : ℂ, ∀ f : G → ℂ, ∫ g : (⊤ : Subgroup G), f g.1 ∂μ = c * ∫ g, f g ∂ν := by sorry
