-- Prove2me | Theorems.hex_47.hex_a5.Thm_GlobalTheory_T_cm_even_theta_series_chart_coeff_integral
-- name    : GlobalTheory.T.cm_even_theta_series_chart_coeff_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:08:14.356146+00:00
-- url     : https://prove2.me/theorems/47a582f6-83e3-5aef-b33e-51ef4a08a951
-- title:
--   T: cm even theta series chart coeff integral
-- statement:
--   The T construction uses the cm even theta series chart coeff integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmEvenThetaSeriesChartCoeffIntegralStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmEvenThetaSeriesChartCoeffIntegralStatement.lean#L7-L8

import Mathlib
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEvenThetaSeriesChartCoeffIntegral
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEvenThetaSeriesChartCoeffIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cm_even_theta_series_chart_coeff_integral : ∀ (d q : ℕ) [Fact q.Prime] (M : Mdl q) (ω : ℂ_[q]) (θ : ℂ → ℂ), d.Prime → d % 16 = 7 → Split d q → IsOK d M.L → M.MChart ω → IsTh d θ → Bd 1 (hat M.ι (C ω * logS) θ) := by sorry
