-- Prove2me | Theorems.hex_2c.hex_9f.Thm_GlobalTheory_T_exists_rescaled_convergent_subsequence
-- name    : GlobalTheory.T.exists_rescaled_convergent_subsequence
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:31:23.638556+00:00
-- url     : https://prove2.me/theorems/2c9f0e6e-8ff7-57d8-a17a-b9366236de7e
-- title:
--   T: exists rescaled convergent subsequence
-- statement:
--   The T construction uses the exists rescaled convergent subsequence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRescaledConvergentSubsequenceStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRescaledConvergentSubsequenceStatement.lean#L9-L10

import Mathlib
import Definitions.hex_76.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRescaledConvergentSubsequence
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_a4.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRescaledConvergentSubsequenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_rescaled_convergent_subsequence : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (g : ℕ → M), (∀ k, g k ≠ 0) → ∃ (c : ℕ → ℂ) (φ : ℕ → ℕ) (G : M), StrictMono φ ∧ G ≠ 0 ∧ ∀ ℓ : Module.Dual ℂ M, Tendsto (fun k => c k * ℓ (g (φ k))) atTop (𝓝 (ℓ G)) := by sorry
