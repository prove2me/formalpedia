-- Prove2me | Theorems.hex_04.hex_a3.Thm_GlobalTheory_CompanionTheory_LocalHypotheses_swTw_apply
-- name    : GlobalTheory.CompanionTheory.LocalHypotheses.swTw_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:39:00.667991+00:00
-- url     : https://prove2.me/theorems/04a3d92f-b363-54b8-86a5-70627b3486f3
-- title:
--   Local Hypotheses: sw Tw apply
-- statement:
--   The Local Hypotheses construction uses the sw Tw apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemTwCentSwTw.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemTwCentSwTw.lean#L36-L36

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalHypotheses
variable {H : Type} [Group H]

theorem GlobalTheory.CompanionTheory.LocalHypotheses.swTw_apply (σ : H →* H) (y : H × H) : swTw σ y = (σ y.2, σ y.1) := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.LocalHypotheses.swTw_apply
