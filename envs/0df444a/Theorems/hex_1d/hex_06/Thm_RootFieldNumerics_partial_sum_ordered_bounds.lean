-- Prove2me | Theorems.hex_1d.hex_06.Thm_RootFieldNumerics_partial_sum_ordered_bounds
-- name    : RootFieldNumerics.partial_sum_ordered_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:59:44.266832+00:00
-- url     : https://prove2.me/theorems/1d068f9a-158c-4397-9f8b-8a7e6893680c
-- title:
--   Root Field Numerics: partial sum ordered bounds
-- statement:
--   The Root Field Numerics construction uses the partial sum ordered bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/PartialSumOrderedBounds.lean#L6-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/PartialSumOrderedBounds.lean#L6-L42

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_85.hex_a5.Def_Development_WeilBound_CoreStatements_FlagImmersions_PartialSumOrderedBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top

theorem RootFieldNumerics.partial_sum_ordered_bounds : ∀ (N j : ℕ) (u : Fin N → ℝ), j ≤ N → 0 < N → (∀ a b : Fin N, a ≤ b → u b ≤ u a) → 0 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), u i) - j * ((∑ i, u i) / N) ∧ (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), u i) - j * ((∑ i, u i) / N) ≤ ∑ i, |u i| ∧ |∑ i, u i| ≤ ∑ i, |u i| := by sorry
