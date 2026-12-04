-- Prove2me | Theorems.hex_1f.hex_21.Thm_GlobalTheory_GaussPairing_continuous_diagProd
-- name    : GlobalTheory.GaussPairing.continuous_diagProd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:07:17.227768+00:00
-- url     : https://prove2.me/theorems/1f2170f2-f07d-52b9-98a3-096f88bc8fa0
-- title:
--   Gauss Pairing: continuous diag Prod
-- statement:
--   The Gauss Pairing construction uses the continuous diag Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L27-L28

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

theorem GlobalTheory.GaussPairing.continuous_diagProd (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) : Continuous (diagProd ys) := by sorry
