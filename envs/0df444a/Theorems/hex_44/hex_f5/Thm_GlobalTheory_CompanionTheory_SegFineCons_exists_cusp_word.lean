-- Prove2me | Theorems.hex_44.hex_f5.Thm_GlobalTheory_CompanionTheory_SegFineCons_exists_cusp_word
-- name    : GlobalTheory.CompanionTheory.SegFineCons.exists_cusp_word
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:40:15.667431+00:00
-- url     : https://prove2.me/theorems/44f52dfb-fecc-5f9d-99f2-90eb759462dd
-- title:
--   Seg Fine Cons: exists cusp word
-- statement:
--   The Seg Fine Cons construction uses the exists cusp word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSubquotientJacquetSegment.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSubquotientJacquetSegment.lean#L44-L50

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_88.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportSubschemeEmbedding
import Definitions.hex_8b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecompositionStatement
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_f7.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityConcat
import Definitions.hex_a9.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetLengthOne
import Definitions.hex_eb.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientJacquetSegment
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegFineCons
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.SegFineCons.exists_cusp_word (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (y : IrrGL k) :
    ∃ (c : ℕ) (x : Fin c → IrrGL k) (hd : ∑ b, (x b).1 = y.1), (∀ b, (x b).IsCusp) ∧ 1 ≤ jm x hd y.rep := by sorry
