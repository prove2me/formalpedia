-- Prove2me | Theorems.hex_32.hex_02.Thm_GlobalTheory_CompanionTheory_PeriodLimit_sq_mul_sum_sq_le
-- name    : GlobalTheory.CompanionTheory.PeriodLimit.sq_mul_sum_sq_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:18:16.290777+00:00
-- url     : https://prove2.me/theorems/320241f4-b2fb-4075-bd87-81c70ae927a8
-- title:
--   Period Limit: sq mul sum sq le
-- statement:
--   The Period Limit construction uses the sq mul sum sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L8-L20

import Mathlib
import Definitions.hex_98.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MulVecEqZeroOfPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PeriodLimit

theorem GlobalTheory.CompanionTheory.PeriodLimit.sq_mul_sum_sq_le {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ) {c : ℝ} (hc : 0 < c)
    (h : (Y - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef) (v : Fin g → ℝ) :
    c ^ 2 * ∑ k, v k ^ 2 ≤ ∑ k, (Y *ᵥ v) k ^ 2 := by sorry
