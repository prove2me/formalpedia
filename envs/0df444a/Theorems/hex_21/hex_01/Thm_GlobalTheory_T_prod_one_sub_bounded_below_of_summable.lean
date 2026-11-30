-- Prove2me | Theorems.hex_21.hex_01.Thm_GlobalTheory_T_prod_one_sub_bounded_below_of_summable
-- name    : GlobalTheory.T.prod_one_sub_bounded_below_of_summable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:02:23.228103+00:00
-- url     : https://prove2.me/theorems/2101b95d-f7dd-45b1-8d57-ca67142ab375
-- title:
--   T: prod one sub bounded below of summable
-- statement:
--   The T construction uses the prod one sub bounded below of summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdOneSubBoundedBelowOfSummableStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdOneSubBoundedBelowOfSummableStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdOneSubBoundedBelowOfSummable
import Definitions.hex_01.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdOneSubBoundedBelowOfSummableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prod_one_sub_bounded_below_of_summable : ∀ (ι : Type) (s : ι → ℝ), (∀ v, 0 ≤ s v) → (∀ v, s v < 1) → Summable s → ∃ δ : ℝ, 0 < δ ∧ ∀ S : Finset ι, δ ≤ ∏ v ∈ S, (1 - s v) := by sorry
