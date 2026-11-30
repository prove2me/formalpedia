-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.form_top_succ_eq_sum_pk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:00:51.468803+00:00
-- url     : https://prove2.me/submissions/70c4a7a9-bfcf-4f92-bcbf-6f59829d7784

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_b4.hex_2f.Def_Development_WeilBound_CoreStatements_FlagImmersions_DecompositionPowerSumsTopDegree
import Definitions.hex_f6.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HomogeneousPowerSumDecomposition
import Theorems.hex_8f.hex_49.Thm_RootFieldNumerics_decomposition_power_sums_top_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (F : RP Ψ N), 2 ≤ N → F.IsHomogeneous (dimFl Ψ N + 1) → ∃ Q : Ψ → ℕ → RP Ψ N, (∀ τ k, 1 ≤ k → k ≤ N → (Q τ k).IsHomogeneous (dimFl Ψ N + 1 - k)) ∧ F = ∑ τ, ∑ k ∈ Finset.Icc 1 N, pk τ k * Q τ k :=
  @RootFieldNumerics.decomposition_power_sums_top_degree
end GlobalTheory.CompanionTheory.Ar.Top
