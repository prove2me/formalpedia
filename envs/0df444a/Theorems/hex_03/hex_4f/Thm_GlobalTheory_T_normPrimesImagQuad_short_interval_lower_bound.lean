-- Prove2me | Theorems.hex_03.hex_4f.Thm_GlobalTheory_T_normPrimesImagQuad_short_interval_lower_bound
-- name    : GlobalTheory.T.normPrimesImagQuad_short_interval_lower_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:28:21.356976+00:00
-- url     : https://prove2.me/theorems/034f6c6f-d074-58a6-a9f7-2c422fb11c11
-- title:
--   T: norm Primes Imag Quad short interval lower bound
-- statement:
--   The T construction uses the norm Primes Imag Quad short interval lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormPrimesImagQuadShortIntervalLowerBoundStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormPrimesImagQuadShortIntervalLowerBoundStatement.lean#L8-L9

import Mathlib
import Definitions.hex_cf.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesImagQuadShortIntervalLowerBound
import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_e6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesImagQuadShortIntervalLowerBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.normPrimesImagQuad_short_interval_lower_bound : ∃ A c c' : ℝ, 0 < A ∧ 0 < c ∧ 0 < c' ∧ ∀ (d M : ℕ) (X h : ℝ), d.Prime → d % 4 = 3 → 100 ≤ d → 3 ≤ M → 1 ≤ X → Real.log (4 * (d : ℝ) * (M : ℝ) ^ 2) ≤ c * Real.sqrt (Real.log X) → Real.exp (-c * Real.sqrt (Real.log X)) ≤ h → h ≤ 1 → c' * h * X / ((4 * (d : ℝ) * (M : ℝ) ^ 2) ^ A * Real.log X) ≤ ((GlobalTheory.Mem.An.normPrimes d M X (X * (1 + h))).card : ℝ) := by sorry
