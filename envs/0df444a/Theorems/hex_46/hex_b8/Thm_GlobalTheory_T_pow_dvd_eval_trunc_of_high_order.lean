-- Prove2me | Theorems.hex_46.hex_b8.Thm_GlobalTheory_T_pow_dvd_eval_trunc_of_high_order
-- name    : GlobalTheory.T.pow_dvd_eval_trunc_of_high_order
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:26.176411+00:00
-- url     : https://prove2.me/theorems/46b87cdc-b4a6-5a03-9391-3fb091a2fa44
-- title:
--   T: pow dvd eval trunc of high order
-- statement:
--   The T construction uses the pow dvd eval trunc of high order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdEvalTruncOfHighOrderStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdEvalTruncOfHighOrderStatement.lean#L6-L7

import Mathlib
import Definitions.hex_27.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdEvalTruncOfHighOrder
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdEvalTruncOfHighOrderStatement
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

theorem GlobalTheory.T.pow_dvd_eval_trunc_of_high_order : ∀ (p : ℕ) (B : Type) [CommRing B] (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → B), (∀ i, ∃ N : ℕ, (p : B) ∣ z i ^ N) → ∃ L : ℕ, ∀ (k : ℕ) (h : MvPowerSeries σ B), (∀ α : σ →₀ ℕ, α.degree < L * k → coeff α h = 0) → ∀ n : σ →₀ ℕ, (p : B) ^ k ∣ MvPolynomial.eval z (trunc' B n h) := by sorry
