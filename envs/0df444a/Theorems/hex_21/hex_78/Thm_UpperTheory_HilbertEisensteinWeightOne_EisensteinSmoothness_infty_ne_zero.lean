-- Prove2me | Theorems.hex_21.hex_78.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_infty_ne_zero
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.infty_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:16:44.990057+00:00
-- url     : https://prove2.me/theorems/2178e900-0e4d-4b7a-8247-6047bf43a5cd
-- title:
--   Eisenstein Smoothness: infty ne zero
-- statement:
--   The Eisenstein Smoothness construction uses the infty ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/HasFDerivAtIntegralSchwartzBilin.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/HasFDerivAtIntegralSchwartzBilin.lean#L20-L20

import Mathlib
import Definitions.hex_42.hex_f4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasFDerivAtIntegralSchwartzBilin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
noncomputable section
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by sorry
