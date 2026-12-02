-- Prove2me | Theorems.hex_0f.hex_1c.Thm_RootFieldNumerics_flag_height_power_sum_zero
-- name    : RootFieldNumerics.flag_height_power_sum_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:14:20.548215+00:00
-- url     : https://prove2.me/theorems/0f1c8529-b8b6-5bc4-89d8-00a253d76a70
-- title:
--   Root Field Numerics: flag height power sum zero
-- statement:
--   The Root Field Numerics construction uses the flag height power sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/FlagHeightPowerSumZero.lean#L27-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/FlagHeightPowerSumZero.lean#L27-L77

import Definitions.hex_07.hex_7f.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsWord
import Definitions.hex_74.hex_0f.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagHeightPowerSumZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open RootFieldNumerics
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagHeightMultilinear

theorem RootFieldNumerics.flag_height_power_sum_zero : ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (τ : Ψ) (Q : RP Ψ N), 2 ≤ N → IsArithVar (GroundTheory.Heights₂.Heights.LowerBoundFree.PFl Ψ N) (dimFl Ψ N + 1) → Q.IsHomogeneous (dimFl Ψ N) → hhFl Ψ N II (pk τ 1 * Q) = 0 := by sorry
