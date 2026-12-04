-- Prove2me | Theorems.hex_2a.hex_2f.Thm_GlobalTheory_GaussPairing_norm_integrandDeriv_le
-- name    : GlobalTheory.GaussPairing.norm_integrandDeriv_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:06:31.914676+00:00
-- url     : https://prove2.me/theorems/2a2f1ce2-cc42-50ce-a29b-817fa1488481
-- title:
--   Gauss Pairing: norm integrand Deriv le
-- statement:
--   The Gauss Pairing construction uses the norm integrand Deriv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L117-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L117-L126

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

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

theorem GlobalTheory.GaussPairing.norm_integrandDeriv_le {B : V →L[ℝ] V →L[ℝ] ℂ} {ε : ℝ}
    (hB : ∀ x, (B x x).re ≤ -(ε * ‖x‖ ^ 2)) (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) (x : V) :
    ‖integrandDeriv ys B x‖ ≤
      (ys.map (‖·‖)).prod * (‖x‖ ^ (2 * ys.length + 2) * Real.exp (-ε * ‖x‖ ^ 2)) := by sorry
