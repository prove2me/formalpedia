-- Prove2me | Theorems.hex_1d.hex_8d.Thm_GlobalTheory_T_reorder_of_unlinked_commute_swap
-- name    : GlobalTheory.T.reorder_of_unlinked_commute_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:08:07.763129+00:00
-- url     : https://prove2.me/theorems/1d8d3d8c-3593-5ba2-aad6-998e59466952
-- title:
--   T: reorder of unlinked commute swap
-- statement:
--   The T construction uses the reorder of unlinked commute swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwapStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwapStatement.lean#L7-L8

import Mathlib
import Definitions.hex_84.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReorderOfUnlinkedCommuteSwap
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_b2.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReorderOfUnlinkedCommuteSwapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reorder_of_unlinked_commute_swap : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.BZSeg.LUnlinkedComm k → GlobalTheory.BZSeg.SwapProd k → GlobalTheory.BZSeg.Reorder k := by sorry
