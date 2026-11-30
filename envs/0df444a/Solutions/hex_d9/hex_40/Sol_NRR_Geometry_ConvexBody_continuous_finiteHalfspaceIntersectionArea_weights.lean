-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.continuous_finiteHalfspaceIntersectionArea_weights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:38:44.107587+00:00
-- url     : https://prove2.me/submissions/82445060-6e8a-429e-965b-58271dab57a3

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
import Definitions.hex_6c.hex_f8.Def_NRR_HalfSpaceCutAreaContinuity
import Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
import Theorems.hex_c0.hex_af.Thm_NRR_Geometry_ConvexBody_continuous_finiteHalfspaceIntersectionArea

set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
variable {ι : Type*}
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    {m n : ℕ} (K : ConvexBody Plane) (u : Fin m → Plane) (hu : ∀ i, u i ≠ 0)
    (c : (Fin n → ℝ) → Fin m → ℝ) (hc : Continuous c) :
    Continuous fun w : Fin n → ℝ => finiteHalfspaceIntersectionArea K u (c w) :=
  continuous_finiteHalfspaceIntersectionArea K u hu c hc
end NRR.Geometry.ConvexBody
