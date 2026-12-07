-- Prove2me | Theorems.hex_40.hex_5a.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_secondGaussDeriv_bound
-- name    : GlobalTheory.CompanionTheory.ParsC.GaussB.secondGaussDeriv_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:51.190085+00:00
-- url     : https://prove2.me/theorems/405a807e-931f-5c98-9744-0ac0243d6fa1
-- title:
--   Gauss B: second Gauss Deriv bound
-- statement:
--   The Gauss B construction uses the second Gauss Deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L153-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L153-L184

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

theorem GlobalTheory.CompanionTheory.ParsC.GaussB.secondGaussDeriv_bound (ε : ℝ) (hε : 0 < ε) (v c w : ℂ) :
    |G2 ε v c w| ≤ 4 * Real.pi ^ 2 * ε ^ 2 * ‖c‖ ^ 2 * Kf (ε • (w - v)) := by sorry
