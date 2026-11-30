-- Prove2me | Theorems.hex_04.hex_65.Thm_GlobalTheory_T_pow_prime_pow_sub_frobeniusTwist_norm_le
-- name    : GlobalTheory.T.pow_prime_pow_sub_frobeniusTwist_norm_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:32:35.239327+00:00
-- url     : https://prove2.me/theorems/0465d8f3-3a10-445c-a028-80d10ec9f85e
-- title:
--   T: pow prime pow sub frobenius Twist norm le
-- statement:
--   The T construction uses the pow prime pow sub frobenius Twist norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PowPrimePowSubFrobeniusTwistNormLeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PowPrimePowSubFrobeniusTwistNormLeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_74.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PowPrimePowSubFrobeniusTwistNormLe
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_bc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PowPrimePowSubFrobeniusTwistNormLeStatement
import Theorems.hex_6d.hex_54.Thm_Formalism_ELL_QuadraticDifferenceHypotheses_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pow_prime_pow_sub_frobeniusTwist_norm_le : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] (l : ℕ) (σ : K →+* K), Unr K l σ → ∀ (s : Type) (A : MvPowerSeries s K), (∀ m, ‖MvPowerSeries.coeff m A‖ ≤ 1) → ∀ (i : ℕ) (h : l ^ i ≠ 0) (m : s →₀ ℕ), ‖MvPowerSeries.coeff m (A ^ (l ^ i) - MvPowerSeries.expand (l ^ i) h (MvPowerSeries.map (σ ^ i) A))‖ ≤ ‖(l : K)‖ := by sorry
