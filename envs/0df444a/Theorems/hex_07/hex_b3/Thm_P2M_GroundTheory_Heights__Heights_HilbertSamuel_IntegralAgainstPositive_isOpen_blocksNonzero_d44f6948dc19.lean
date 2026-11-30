-- Prove2me | Theorems.hex_07.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_isOpen_blocksNonzero_d44f6948dc19
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_isOpen_blocksNonzero_d44f6948dc19
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:44.478245+00:00
-- url     : https://prove2.me/theorems/07b3533a-6cf8-5d51-96c6-d83d055437ae
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive is Open blocks Nonzero d44f6948dc19: P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive is Open b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive is Open blocks Nonzero d44f6948dc19 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive is Open blocks Nonzero d44f6948dc19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralAgainstPositive.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralAgainstPositive.lean#L26-L32

import Mathlib
import Definitions.hex_9b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntegralAgainstPositive
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralAgainstPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.IntegralAgainstPositive
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_isOpen_blocksNonzero_d44f6948dc19 : IsOpen {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IntegralAgainstPositive».«isOpen_blocksNonzero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_isOpen_blocksNonzero_d44f6948dc19
