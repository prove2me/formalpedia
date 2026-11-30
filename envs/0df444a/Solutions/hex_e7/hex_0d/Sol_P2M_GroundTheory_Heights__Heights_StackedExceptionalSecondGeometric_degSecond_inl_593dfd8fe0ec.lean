-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_degSecond_inl_593dfd8fe0ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:07:59.960964+00:00
-- url     : https://prove2.me/submissions/fbe944be-a0cf-4cbb-a864-62a11aa011ba

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_b8.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
theorem _root_.solution : degSecond (Sum.inl ()) = 0 := by
  rw [degSecond, pullDeg, Function.extend_apply' _ _ _ (by rintro ⟨u, hu⟩; exact Sum.inr_ne_inl hu)]
  rfl
end GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
