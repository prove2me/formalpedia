-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.bumpG_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:03:16.220089+00:00
-- url     : https://prove2.me/submissions/d47194cc-597d-4e1c-b509-e82c30e7f9fc

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Theorems.hex_b2.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_bumpG_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (x₀ : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {x : E}
    (hx : x ∈ Metric.closedBall x₀ r) : bumpG x₀ hr hrR x = 1 := by
  rw [bumpG_apply, (bumpGR x₀ hr hrR).one_of_mem_closedBall hx, Complex.ofReal_one]
end GroundTheory.Automorphic.Sobolev
