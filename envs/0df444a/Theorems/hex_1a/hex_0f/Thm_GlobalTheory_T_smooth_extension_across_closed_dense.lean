-- Prove2me | Theorems.hex_1a.hex_0f.Thm_GlobalTheory_T_smooth_extension_across_closed_dense
-- name    : GlobalTheory.T.smooth_extension_across_closed_dense
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:57.407113+00:00
-- url     : https://prove2.me/theorems/1a0f13fe-7986-4207-a9e8-639fc14ca4d3
-- title:
--   T: smooth extension across closed dense
-- statement:
--   The T construction uses the smooth extension across closed dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothExtensionAcrossClosedDenseStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothExtensionAcrossClosedDenseStatement.lean#L8-L9

import Mathlib
import Definitions.hex_03.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothExtensionAcrossClosedDense
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ab.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothExtensionAcrossClosedDenseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_extension_across_closed_dense : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (B : Set X) (u : X → ℝ), IsClosed B → Dense Bᶜ → (∀ x, ∃ (N : Set X) (E : X → ℝ), IsOpen N ∧ x ∈ N ∧ A.SmoothOn N E ∧ ∀ y ∈ N, y ∉ B → E y = u y) → ∃ u' : X → ℝ, A.Smooth u' ∧ ∀ y ∉ B, u' y = u y := by sorry
