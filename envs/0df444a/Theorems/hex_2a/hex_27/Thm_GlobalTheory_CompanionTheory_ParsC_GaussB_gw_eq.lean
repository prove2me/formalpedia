-- Prove2me | Theorems.hex_2a.hex_27.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_gw_eq
-- name    : GlobalTheory.CompanionTheory.ParsC.GaussB.gw_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:20.610573+00:00
-- url     : https://prove2.me/theorems/2a27a5d7-ad59-547f-8871-4fd69b5abb52
-- title:
--   Gauss B: gw eq
-- statement:
--   The Gauss B construction uses the gw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L84-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L84-L84

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.GaussB

theorem GlobalTheory.CompanionTheory.ParsC.GaussB.gw_eq (ε : ℝ) (v w : ℂ) : gw ε v w = Real.exp (-Real.pi * ε ^ 2 * ‖w - v‖ ^ 2) := by sorry
