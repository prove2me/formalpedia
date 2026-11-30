-- Prove2me | Theorems.hex_33.hex_f4.Thm_GlobalTheory_T_removable_log_growth_singularity
-- name    : GlobalTheory.T.removable_log_growth_singularity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:33:12.001388+00:00
-- url     : https://prove2.me/theorems/33f43271-50ca-4efe-8b7a-a5bd2391bf21
-- title:
--   T: removable log growth singularity
-- statement:
--   The T construction uses the removable log growth singularity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagDomainUnitaryTriangularStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagDomainUnitaryTriangularStatement.lean#L6-L7

import Mathlib
import Definitions.hex_17.hex_74.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainUnitaryTriangular
import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainUnitaryTriangularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Metric
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.removable_log_growth_singularity : ∀ (n : ℕ) (S : Finset (Fin n)) (φ : (Fin n → ℂ) → ℂ) (ρ C : ℝ) (N : ℕ), 0 < ρ → DifferentiableOn ℂ φ {z ∈ ball (0 : Fin n → ℂ) ρ | ∀ i ∈ S, z i ≠ 0} → (∀ z ∈ ball (0 : Fin n → ℂ) ρ, (∀ i ∈ S, z i ≠ 0) → ‖φ z‖ ≤ C * (1 + ∑ i ∈ S, |Real.log ‖z i‖|) ^ N) → ∃ ψ : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ ψ (ball 0 ρ) ∧ ∀ z ∈ ball (0 : Fin n → ℂ) ρ, (∀ i ∈ S, z i ≠ 0) → ψ z = φ z := by sorry
