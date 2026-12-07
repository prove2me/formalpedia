-- Prove2me | Theorems.hex_2d.hex_3a.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_firstGaussDeriv_bound
-- name    : GlobalTheory.CompanionTheory.ParsC.GaussB.firstGaussDeriv_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:48.751128+00:00
-- url     : https://prove2.me/theorems/2d3a4f32-0e30-5950-9f93-9e8507904e63
-- title:
--   Gauss B: first Gauss Deriv bound
-- statement:
--   The Gauss B construction uses the first Gauss Deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L125-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L125-L149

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

theorem GlobalTheory.CompanionTheory.ParsC.GaussB.firstGaussDeriv_bound (ε : ℝ) (hε : 0 < ε) (v c w : ℂ) :
    |G1 ε v c w| ≤ 2 * Real.pi * ε * ‖c‖ * Kf (ε • (w - v)) := by sorry
