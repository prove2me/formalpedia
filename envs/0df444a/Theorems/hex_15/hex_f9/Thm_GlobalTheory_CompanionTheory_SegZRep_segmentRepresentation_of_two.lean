-- Prove2me | Theorems.hex_15.hex_f9.Thm_GlobalTheory_CompanionTheory_SegZRep_segmentRepresentation_of_two
-- name    : GlobalTheory.CompanionTheory.SegZRep.segmentRepresentation_of_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:33:22.291738+00:00
-- url     : https://prove2.me/theorems/15f9de0d-ca7f-5609-8245-3c81f1d1f448
-- title:
--   Seg ZRep: segment Representation of two
-- statement:
--   The Seg ZRep construction uses the segment Representation of two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniqueIrreducibleSubLengthTwo.lean#L416-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniqueIrreducibleSubLengthTwo.lean#L416-L426

import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_64.hex_f3.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentationIff
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_91.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquiv
import Definitions.hex_44.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdMapInjective
import Definitions.hex_99.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentTermInjective
import Definitions.hex_83.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProduct
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_2e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientCuspidalPermutation
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_a9.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetLengthOne
import Definitions.hex_07.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetSegmentLengthTwo
import Definitions.hex_c3.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetSegmentInduction
import Definitions.hex_f7.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityConcat
import Definitions.hex_4a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecomposition
import Definitions.hex_2f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLength
import Definitions.hex_8f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeCuspidalPairLength
import Definitions.hex_eb.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientJacquetSegment
import Definitions.hex_b2.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivOfMultiplicityOneUniqueFactor
import Definitions.hex_10.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniqueIrreducibleSubLengthTwo
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.CompanionTheory.SegFine2 (seg2)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegZRep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.SegZRep.segmentRepresentation_of_two :
    (∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (d : ℕ), 0 < d →
      ∀ σ : IrrRep (GL (Fin d) k), IsCuspidal σ.ρ →
        ∃ S : Subrepresentation (multiProd (GlobalTheory.Published.consecBlocks 2 d) (segTerm σ.ρ 2)),
          S.toRepresentation.IsIrreducible ∧
          (∀ S' : Subrepresentation (multiProd (GlobalTheory.Published.consecBlocks 2 d) (segTerm σ.ρ 2)),
            S'.toRepresentation.IsIrreducible → S' = S) ∧
          Nonempty ((jac (GlobalTheory.Published.consecBlocks 2 d) S.toRepresentation).Equiv (piTensor (segTerm σ.ρ 2)))) →
    GlobalTheory.Published.SegmentRepresentation := by sorry
