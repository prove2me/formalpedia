-- Prove2me | Theorems.hex_42.hex_93.Thm_RootFieldNumerics_HH_sum_xDeg
-- name    : RootFieldNumerics.HH.sum_xDeg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:14:26.718813+00:00
-- url     : https://prove2.me/theorems/42934e80-ec72-552b-b82d-c25418915616
-- title:
--   HH: sum x Deg
-- statement:
--   The HH construction uses the sum x Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/FlagHeightPowerSumZero.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/FlagHeightPowerSumZero.lean#L9-L24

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

theorem RootFieldNumerics.HH.sum_xDeg {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} (τ : Ψ) :
    ∑ i : Fin N, GroundTheory.Heights₂.Heights.LowerBoundFree.xDeg Ψ N (τ, i) = 0 := by sorry
