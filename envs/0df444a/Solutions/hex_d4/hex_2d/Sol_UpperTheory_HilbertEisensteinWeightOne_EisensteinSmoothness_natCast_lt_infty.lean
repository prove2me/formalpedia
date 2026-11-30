-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.natCast_lt_infty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:14:48.567253+00:00
-- url     : https://prove2.me/submissions/3a459a60-11a0-4291-b70b-e9254208586e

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
namespace UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
theorem _root_.solution (m : ℕ) : (m : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m)
end UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
