-- Prove2me | Theorems.hex_0b.hex_f6.Thm_GlobalTheory_SerTransport_padicTransportSeries_mul
-- name    : GlobalTheory.SerTransport.padicTransportSeries_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:51:28.169806+00:00
-- url     : https://prove2.me/theorems/0bf66f87-7a17-5ad7-9bc4-070e0d779433
-- title:
--   Ser Transport: padic Transport Series mul
-- statement:
--   The Ser Transport construction uses the padic Transport Series mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorSeriesInParameterRescaleOfAlgebraic.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorSeriesInParameterRescaleOfAlgebraic.lean#L71-L82

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.SerTransport
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.SerTransport.padicTransportSeries_mul (lam : Qbar →+* ℂ_[p]) {F G : ℂ → ℂ} (hF : AlgEnt F) (hG : AlgEnt G) :
    AlgEnt (fun z => F z * G z) ∧
      GL3Theta.ser1 lam (fun z => F z * G z) = GL3Theta.ser1 lam F * GL3Theta.ser1 lam G := by sorry
