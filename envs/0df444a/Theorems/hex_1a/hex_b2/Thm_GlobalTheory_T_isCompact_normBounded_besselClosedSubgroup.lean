-- Prove2me | Theorems.hex_1a.hex_b2.Thm_GlobalTheory_T_isCompact_normBounded_besselClosedSubgroup
-- name    : GlobalTheory.T.isCompact_normBounded_besselClosedSubgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:40:13.995857+00:00
-- url     : https://prove2.me/theorems/1ab2ff2e-e825-5f52-812e-e45332e5b124
-- title:
--   T: is Compact norm Bounded bessel Closed Subgroup
-- statement:
--   The T construction uses the is Compact norm Bounded bessel Closed Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCompactNormBoundedBesselClosedSubgroupStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCompactNormBoundedBesselClosedSubgroupStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroup
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCompact_normBounded_besselClosedSubgroup : ∀ (k r : ℕ) (S : Set (Mat k r)), IsClosedSub k r S → ∀ R : ℝ, IsCompact {g | g ∈ S ∧ opn g ≤ R} := by sorry
