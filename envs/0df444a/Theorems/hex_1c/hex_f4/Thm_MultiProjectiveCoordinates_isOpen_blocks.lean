-- Prove2me | Theorems.hex_1c.hex_f4.Thm_MultiProjectiveCoordinates_isOpen_blocks
-- name    : MultiProjectiveCoordinates.isOpen_blocks
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:49:38.292737+00:00
-- url     : https://prove2.me/theorems/1cf457d2-cd50-5b46-a97a-326566453699
-- title:
--   Multi Projective Coordinates: is Open blocks
-- statement:
--   The Multi Projective Coordinates construction uses the is Open blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/AevalEqZeroOfMem.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/AevalEqZeroOfMem.lean#L10-L13

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_AevalEqZeroOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open MultiProjectiveCoordinates
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem MultiProjectiveCoordinates.isOpen_blocks : IsOpen {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry
