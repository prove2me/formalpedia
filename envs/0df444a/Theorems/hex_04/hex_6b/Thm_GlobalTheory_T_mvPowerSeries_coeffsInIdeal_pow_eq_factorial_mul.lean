-- Prove2me | Theorems.hex_04.hex_6b.Thm_GlobalTheory_T_mvPowerSeries_coeffsInIdeal_pow_eq_factorial_mul
-- name    : GlobalTheory.T.mvPowerSeries_coeffsInIdeal_pow_eq_factorial_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:40:56.338936+00:00
-- url     : https://prove2.me/theorems/046b363c-90b8-5cbb-a4cf-16bf2022a061
-- title:
--   T: mv Power Series coeffs In Ideal pow eq factorial mul
-- statement:
--   The T construction uses the mv Power Series coeffs In Ideal pow eq factorial mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesCoeffsInIdealPowEqFactorialMulStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesCoeffsInIdealPowEqFactorialMulStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesCoeffsInIdealPowEqFactorialMul
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_8e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesCoeffsInIdealPowEqFactorialMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mvPowerSeries_coeffsInIdeal_pow_eq_factorial_mul : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ J : Ideal B, (∀ x ∈ J, ∃ y ∈ J, x ^ p = p * y) → ∀ (τ : Type) (w : MvPowerSeries τ B), (∀ α, coeff α w ∈ J) → ∀ n : ℕ, 0 < n → ∃ y : MvPowerSeries τ B, (∀ α, coeff α y ∈ J) ∧ w ^ n = (n.factorial : MvPowerSeries τ B) * y := by sorry
