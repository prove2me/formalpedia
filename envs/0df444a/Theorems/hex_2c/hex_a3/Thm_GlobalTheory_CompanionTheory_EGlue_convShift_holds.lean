-- Prove2me | Theorems.hex_2c.hex_a3.Thm_GlobalTheory_CompanionTheory_EGlue_convShift_holds
-- name    : GlobalTheory.CompanionTheory.EGlue.convShift_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:09.446438+00:00
-- url     : https://prove2.me/theorems/2ca36c0f-0d2f-5ef5-a886-5f66fe753a4b
-- title:
--   EGlue: conv Shift holds
-- statement:
--   The EGlue construction uses the conv Shift holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceShift.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceShift.lean#L8-L12

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_59.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue

theorem GlobalTheory.CompanionTheory.EGlue.convShift_holds : ConvShift := by sorry
