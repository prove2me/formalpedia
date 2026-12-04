-- Prove2me | Theorems.hex_43.hex_f8.Thm_GlobalTheory_GaussPairing_evalDiag_apply
-- name    : GlobalTheory.GaussPairing.evalDiag_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:01:29.581149+00:00
-- url     : https://prove2.me/theorems/43f85daa-f8e7-52e2-9e2f-0671dd9189a1
-- title:
--   Gauss Pairing: eval Diag apply
-- statement:
--   The Gauss Pairing construction uses the eval Diag apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L16-L16

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.GaussPairing.evalDiag_apply (x : V) (B : V →L[ℝ] V →L[ℝ] ℂ) : evalDiag x B = B x x := by sorry

attribute [defeq] GlobalTheory.GaussPairing.evalDiag_apply
