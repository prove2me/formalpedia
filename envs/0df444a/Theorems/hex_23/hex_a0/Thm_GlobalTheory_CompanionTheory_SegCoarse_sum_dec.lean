-- Prove2me | Theorems.hex_23.hex_a0.Thm_GlobalTheory_CompanionTheory_SegCoarse_sum_dec
-- name    : GlobalTheory.CompanionTheory.SegCoarse.sum_dec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:26:17.325621+00:00
-- url     : https://prove2.me/theorems/23a008fe-992c-56b3-9fb7-af13f9f3b930
-- title:
--   Seg Coarse: sum dec
-- statement:
--   The Seg Coarse construction uses the sum dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcatApplyEquiv.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcatApplyEquiv.lean#L81-L83

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_30.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcatApplyEquiv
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegCoarse
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.SegCoarse.sum_dec (Δ : Segment k) : ∑ a, (dec Δ a).1 = Δ.deg := by sorry
