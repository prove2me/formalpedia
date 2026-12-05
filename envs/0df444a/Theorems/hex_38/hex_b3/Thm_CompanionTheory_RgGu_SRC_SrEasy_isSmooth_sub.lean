-- Prove2me | Theorems.hex_38.hex_b3.Thm_CompanionTheory_RgGu_SRC_SrEasy_isSmooth_sub
-- name    : CompanionTheory.RgGu.SRC.SrEasy.isSmooth_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:51:06.715005+00:00
-- url     : https://prove2.me/theorems/38b36dfd-dafd-5d0a-b2a3-1fa06790f252
-- title:
--   Sr Easy: is Smooth sub
-- statement:
--   The Sr Easy construction uses the is Smooth sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/SegmentSubquotients/SrEasy.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/SegmentSubquotients/SrEasy.lean#L35-L40

import Mathlib
import Definitions.hex_cf.hex_75.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegTwo
import Definitions.hex_a1.hex_23.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_HasFiniteLengthJacSub
import Definitions.hex_02.hex_35.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_IrreducibleSegments_IsIrreduciblePiTensorSegTerm
import Definitions.hex_2a.hex_e9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SocleOfMultiplicityOne
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrrRepInjectiveStatement
import Definitions.hex_68.hex_a8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspStdSubGeneric
import Definitions.hex_55.hex_cd.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskyCosets_Imports
import Definitions.hex_59.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusReciprocityNonzero
import Definitions.hex_30.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcatApplyEquiv
import Definitions.hex_2d.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentJacquetTwoFactorSplit
import Definitions.hex_a4.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcatenatedJacquetMultiplicityFactorization
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_04.hex_a9.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SrEasy
import Theorems.hex_61.hex_06.Thm_GlobalTheory_CompanionTheory_JacExp_isSmooth_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.SegmentRepModel
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.SRC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open CompanionTheory.RgGu.SRC.SrEasy

theorem CompanionTheory.RgGu.SRC.SrEasy.isSmooth_sub {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ G V} (hπ : IsSmooth π) (S : Subrepresentation π) : IsSmooth S.toRepresentation := by sorry
