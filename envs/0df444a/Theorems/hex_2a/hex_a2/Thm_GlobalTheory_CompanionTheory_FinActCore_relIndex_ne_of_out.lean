-- Prove2me | Theorems.hex_2a.hex_a2.Thm_GlobalTheory_CompanionTheory_FinActCore_relIndex_ne_of_out
-- name    : GlobalTheory.CompanionTheory.FinActCore.relIndex_ne_of_out
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T03:05:42.446502+00:00
-- url     : https://prove2.me/theorems/2aa2c6fc-7c03-580a-8ebd-0d4e365a7918
-- title:
--   Fin Act Core: rel Index ne of out
-- statement:
--   The Fin Act Core construction uses the rel Index ne of out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictedProductIntegral.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictedProductIntegral.lean#L20-L39

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_87.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPairProjection
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_1b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisExtra
import Definitions.hex_29.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictedProductQuotientStatement
import Definitions.hex_db.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductHeckeSumStatement
import Definitions.hex_a7.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.FA
open scoped Classical
open GlobalTheory.CompanionTheory.FinActS
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinActCore

theorem GlobalTheory.CompanionTheory.FinActCore.relIndex_ne_of_out {G : Type} [Group G] (L K : Subgroup G) (hLK : L ≤ K)
    (h : {q : G ⧸ L | q.out ∈ K}.Finite) : L.relIndex K ≠ 0 := by sorry
