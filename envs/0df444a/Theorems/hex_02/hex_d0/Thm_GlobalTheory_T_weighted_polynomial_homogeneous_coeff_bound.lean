-- Prove2me | Theorems.hex_02.hex_d0.Thm_GlobalTheory_T_weighted_polynomial_homogeneous_coeff_bound
-- name    : GlobalTheory.T.weighted_polynomial_homogeneous_coeff_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:40:27.626467+00:00
-- url     : https://prove2.me/theorems/02d0b8a2-7d23-4c9e-8b33-b55d1fafdd8f
-- title:
--   T: weighted polynomial homogeneous coeff bound
-- statement:
--   The T construction uses the weighted polynomial homogeneous coeff bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GapEqWeightSubNextStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GapEqWeightSubNextStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GapEqWeightSubNext
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_ca.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GapEqWeightSubNextStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weighted_polynomial_homogeneous_coeff_bound : ∀ (Ψ : Type) [Fintype Ψ] (N n : ℕ), ∃ Cst : ℝ, (∀ (Q : MvPolynomial (Ψ × Fin N) ℝ) (M : ℝ), Q.IsHomogeneous n → (toWt Q).IsHomogeneous n ∧ ((∀ m, |coeff m Q| ≤ M) → ∀ m, |coeff m (toWt Q)| ≤ Cst * M)) ∧ ∀ (Q : MvPolynomial (Option (Ψ × Fin N)) ℝ) (M : ℝ), Q.IsHomogeneous n → (toWtS Q).IsHomogeneous n ∧ ((∀ m, |coeff m Q| ≤ M) → ∀ m, |coeff m (toWtS Q)| ≤ Cst * M) := by sorry
