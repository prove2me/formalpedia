-- Prove2me | Theorems.hex_00.hex_1d.Thm_GlobalTheory_CompanionTheory_QuotStageInt_count_inv
-- name    : GlobalTheory.CompanionTheory.QuotStageInt.count_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:38:52.283441+00:00
-- url     : https://prove2.me/theorems/001d4de3-9fe9-54cd-8d35-98747b01e7c4
-- title:
--   Quot Stage Int: count inv
-- statement:
--   The Quot Stage Int construction uses the count inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnormOfRealToRealLe.lean#L123-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnormOfRealToRealLe.lean#L123-L132

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_b7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnormOfRealToRealLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotStageInt

theorem GlobalTheory.CompanionTheory.QuotStageInt.count_inv {K : Type*} [Group K] [MeasurableSpace K] [MeasurableSingletonClass K]
    [Countable K] : (Measure.count : Measure K).IsInvInvariant := by sorry
