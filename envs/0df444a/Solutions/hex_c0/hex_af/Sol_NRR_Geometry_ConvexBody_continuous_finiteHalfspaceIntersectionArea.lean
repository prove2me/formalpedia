-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.continuous_finiteHalfspaceIntersectionArea
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:29:06.019747+00:00
-- url     : https://prove2.me/submissions/ecb49ce0-1d63-4888-a435-30d128ff25f2

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
import Definitions.hex_6c.hex_f8.Def_NRR_HalfSpaceCutAreaContinuity
import Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
import Theorems.hex_d1.hex_bd.Thm_NRR_Geometry_ConvexBody_continuous_finiteHalfspaceIntersectionArea_pi

set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
variable {ι : Type*}
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    {α : Type*} [TopologicalSpace α] [Fintype ι]
    (K : ConvexBody Plane) (u : ι → Plane) (hu : ∀ i, u i ≠ 0)
    (c : α → ι → ℝ) (hc : Continuous c) :
    Continuous fun a : α => finiteHalfspaceIntersectionArea K u (c a) :=
  (continuous_finiteHalfspaceIntersectionArea_pi K u hu).comp hc
end NRR.Geometry.ConvexBody
