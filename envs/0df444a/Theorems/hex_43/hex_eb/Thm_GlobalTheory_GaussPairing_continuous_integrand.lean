-- Prove2me | Theorems.hex_43.hex_eb.Thm_GlobalTheory_GaussPairing_continuous_integrand
-- name    : GlobalTheory.GaussPairing.continuous_integrand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:24:33.684634+00:00
-- url     : https://prove2.me/theorems/43eb8395-ebec-5b3d-b074-6d3ae1bd2ff9
-- title:
--   Gauss Pairing: continuous integrand
-- statement:
--   The Gauss Pairing construction uses the continuous integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L94-L96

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
variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

theorem GlobalTheory.GaussPairing.continuous_integrand (B : V →L[ℝ] V →L[ℝ] ℂ) (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) :
    Continuous fun x => Complex.exp (B x x) * diagProd ys x := by sorry
