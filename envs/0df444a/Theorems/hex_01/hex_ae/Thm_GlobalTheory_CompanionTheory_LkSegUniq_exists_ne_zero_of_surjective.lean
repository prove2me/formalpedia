-- Prove2me | Theorems.hex_01.hex_ae.Thm_GlobalTheory_CompanionTheory_LkSegUniq_exists_ne_zero_of_surjective
-- name    : GlobalTheory.CompanionTheory.LkSegUniq.exists_ne_zero_of_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:24:57.777363+00:00
-- url     : https://prove2.me/theorems/01aee810-29de-5f05-a544-4a6ec31e5e79
-- title:
--   Lk Seg Uniq: exists ne zero of surjective
-- statement:
--   The Lk Seg Uniq construction uses the exists ne zero of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/IrreducibleSubSegmentProduct.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/IrreducibleSubSegmentProduct.lean#L33-L39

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

theorem GlobalTheory.CompanionTheory.LkSegUniq.exists_ne_zero_of_surjective {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (hσ : σ.IsIrreducible)
    (φ : ρ.IntertwiningMap σ) (hφ : Function.Surjective φ) : ∃ v, φ v ≠ 0 := by sorry
