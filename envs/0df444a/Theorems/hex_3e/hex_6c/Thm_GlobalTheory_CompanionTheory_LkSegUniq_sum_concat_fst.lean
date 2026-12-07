-- Prove2me | Theorems.hex_3e.hex_6c.Thm_GlobalTheory_CompanionTheory_LkSegUniq_sum_concat_fst
-- name    : GlobalTheory.CompanionTheory.LkSegUniq.sum_concat_fst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:25:29.197513+00:00
-- url     : https://prove2.me/theorems/3e6c935f-a118-5939-9689-170c3b9b1197
-- title:
--   Lk Seg Uniq: sum concat fst
-- statement:
--   The Lk Seg Uniq construction uses the sum concat fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/IrreducibleSubSegmentProduct.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/IrreducibleSubSegmentProduct.lean#L78-L84

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_b2.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportSubschemeEmbeddingStatement
import Definitions.hex_7f.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusReciprocityNonzeroStatement
import Definitions.hex_ca.hex_35.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_ExistsSocleSegmentProductStatement
import Definitions.hex_21.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_ExistsSegmentRepresentationStatement
import Definitions.hex_8c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetLengthOneStatement
import Definitions.hex_f2.hex_15.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_FineJacquetSegmentLengthTwoStatement
import Definitions.hex_e1.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_FineJacquetSegmentInductionStatement
import Definitions.hex_9d.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityConcatStatement
import Definitions.hex_8b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecompositionStatement
import Definitions.hex_73.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_IrreducibleSubSegmentProduct
import Theorems.hex_c8.hex_7e.Thm_GlobalTheory_CompanionTheory_SegFineCons_sum_concat_fst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory.Parabolic (Embeds)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LkSegUniq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LkSegUniq.sum_concat_fst {s N : ℕ} (y : Fin s → IrrGL k) (hy : ∑ a, (y a).1 = N) (c : Fin s → ℕ)
    (x : ∀ a, Fin (c a) → IrrGL k) (hx : ∀ a, ∑ i, (x a i).1 = (y a).1) :
    ∑ i, (concat c x i).1 = N := by sorry
