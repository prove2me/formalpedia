-- Prove2me | Theorems.hex_04.hex_e4.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_continuous_firstGaussDeriv
-- name    : GlobalTheory.CompanionTheory.ParsC.GaussB.continuous_firstGaussDeriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:24.125628+00:00
-- url     : https://prove2.me/theorems/04e4ed6b-8d41-5456-b9d6-67997e17c208
-- title:
--   Gauss B: continuous first Gauss Deriv
-- statement:
--   The Gauss B construction uses the continuous first Gauss Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L106-L111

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

theorem GlobalTheory.CompanionTheory.ParsC.GaussB.continuous_firstGaussDeriv (ε : ℝ) (v c : ℂ) : Continuous (G1 ε v c) := by sorry
